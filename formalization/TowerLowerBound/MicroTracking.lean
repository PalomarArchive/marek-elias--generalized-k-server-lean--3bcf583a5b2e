module

public import TowerLowerBound.MicroRuns

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Lift an arbitrary feasible outer schedule to genuine serving vertices for
every finite micro-prefix. The cost proof retains an initial helper potential. -/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

theorem schedule_head_mem {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (es : List (Fin (d + 1))) (p : ℕ) (ps : List ℕ)
    (adm : List.Forall₂ (fun q Q => q ∈ Q ∧ q ∈ g.Y) (p :: ps) (extendedRequests G size st es)) :
    p ∈ G.ask st.outer := by
  obtain ⟨Q, heq⟩ := extendedRequests_cons G size st es
  rw [heq] at adm
  cases adm with
  | cons head _ => exact head.1

theorem schedule_nonempty {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (es : List (Fin (d + 1))) (ps : List ℕ)
    (adm : List.Forall₂ (fun q Q => q ∈ Q ∧ q ∈ g.Y) ps (extendedRequests G size st es)) : ps ≠ [] := by
  intro he
  have len := adm.length_eq
  obtain ⟨Q, hQ⟩ := extendedRequests_cons G size st es
  rw [he, hQ] at len
  simp at len

theorem comparisonHelpers_distance_bound {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st st' : MicroState d G) (p q : ℕ)
    (hp : p ∈ G.ask st.outer) (hq : q ∈ G.ask st'.outer) :
    d1 (comparisonHelpers S G size st p hp) (comparisonHelpers S G size st' q hq) ≤ helperSpan S :=
  helper_distance_bound S _ _

/-- Each list element is a serving configuration for exactly one micro-request.
No terminal tracking correction or unused pending point is appended to the list. -/
theorem tracking_lift {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G)
    (es : List (Fin (d + 1))) (x : Config d) (start p : ℕ) (ps : List ℕ)
    (hp : p ∈ G.ask st.outer)
    (adm : List.Forall₂ (fun q Q => q ∈ Q ∧ q ∈ g.Y) (p :: ps) (extendedRequests G size st es)) :
    ∃ vs : List (Config (d + 1)),
      List.Forall₂ (fun z r => Serves z r ∧ InSupport (microSupport S g) z)
        vs (microRequests S G size st es) ∧
      travelCost (joinConfig x (start : ℝ)) vs ≤
        d1 x (comparisonHelpers S G size st p hp) + (lineCost start (p :: ps) : ℝ) +
        η / (h : ℝ) * microAuxCost S G size st es +
        helperSpan S * (outerReplies G size st es).length := by
  induction es generalizing st x start p ps with
  | nil =>
    refine ⟨[], List.Forall₂.nil, ?_⟩
    simp only [travelCost, microAuxCost, outerReplies, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    have := d1_nonneg x (comparisonHelpers S G size st p hp)
    have : (0 : ℝ) ≤ (lineCost start (p :: ps) : ℝ) := Nat.cast_nonneg _
    linarith
  | cons i es ih =>
    revert adm
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro adm
      let st' : MicroState d G := ⟨st.label, G.step st.outer (blockEquiv G size st.outer st.label).val⟩
      have tailAdm : List.Forall₂ (fun q Q => q ∈ Q ∧ q ∈ g.Y) ps (extendedRequests G size st' es) := by
        simp only [extendedRequests, if_true, microStep_outer] at adm
        cases adm with
        | cons _ tail => exact tail
      cases ps with
      | nil => exact (schedule_nonempty G size st' es [] tailAdm rfl).elim
      | cons q qs =>
        have hq := schedule_head_mem G size st' es q qs tailAdm
        obtain ⟨vs, legal, bound⟩ := ih st' (comparisonHelpers S G size st p hp) p q qs hq tailAdm
        simp only [microRequests, microStep_outer, microAuxCost, d1_self, zero_add, outerReplies,
          if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        refine ⟨comparisonPosition S G size st p hp :: vs,
          List.Forall₂.cons ⟨micro_comparison_serves S G size st p hp,
            micro_comparison_supported S G size st p hp⟩ legal, ?_⟩
        have entry := comparisonHelpers_distance_bound S G size st st' p q hp hq
        simp only [travelCost, comparisonPosition, d1_join, ← nat_dist_cast]
        simp only [lineCost, Nat.cast_add] at bound ⊢
        nlinarith
    · intro adm
      let st' : MicroState d G := ⟨labelUpdate st.label j (labelCoord (request st.label) j), st.outer⟩
      have nextAdm : List.Forall₂ (fun q Q => q ∈ Q ∧ q ∈ g.Y) (p :: ps)
          (extendedRequests G size st' es) := by
        simpa only [extendedRequests, if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper] using! adm
      obtain ⟨vs, legal, bound⟩ := ih st' (comparisonHelpers S G size st p hp) p p ps hp nextAdm
      simp only [microRequests, microAuxCost, outerReplies,
        if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper]
      refine ⟨comparisonPosition S G size st p hp :: vs,
        List.Forall₂.cons ⟨micro_comparison_serves S G size st p hp,
          micro_comparison_supported S G size st p hp⟩ legal, ?_⟩
      have correction := micro_helper_tracking S hh hη G size st j p hp
      simp only [travelCost, comparisonPosition, d1_join, ← nat_dist_cast]
      simp only [lineCost, Nat.dist_self, Nat.cast_add, zero_add] at bound ⊢
      nlinarith

/-- The total helper diameter pays for the initial move from zero. Each outer
completion allows one additional block entry, including an unused final entry. -/
theorem lift_one_schedule {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (es : List (Fin (d + 1)))
    (P : SetTrace g.Y 0 (extendedRequests G size (microInitial d G) es)) :
    ∃ T : Trace (microRequests S G size (microInitial d G) es),
      FeasibleIn (microSupport S g) _ T ∧ T.cost ≤ (P.cost : ℝ) +
        η / (h : ℝ) * microAuxCost S G size (microInitial d G) es +
        helperSpan S * ((outerReplies G size (microInitial d G) es).length + 1) := by
  have nonempty := schedule_nonempty G size (microInitial d G) es P.points P.admissible
  rcases P with ⟨points, startMem, adm⟩
  cases points with
  | nil => exact (nonempty rfl).elim
  | cons p ps =>
    have hp := schedule_head_mem G size (microInitial d G) es p ps adm
    obtain ⟨vs, legal, bound⟩ := tracking_lift S hh hη G size (microInitial d G) es
      (zeroConfig d) 0 p ps hp adm
    have serving : List.Forall₂ Serves vs (microRequests S G size (microInitial d G) es) :=
      legal.imp (fun _ _ h => h.1)
    have supported : ∀ z ∈ vs, InSupport (microSupport S g) z := by
      have rel := legal.imp (fun _ _ h => And.intro h.2 h.1)
      exact ((List.forall₂_and_left _ _).mp rel).1
    refine ⟨pointsTrace _ vs serving.length_eq,
      ⟨pointsTrace_feasible _ _ serving,
        pointsTrace_supported _ (microSupport_zero S g) _ _ serving.length_eq supported⟩, ?_⟩
    rw [pointsTrace_cost]
    have entry : d1 (zeroConfig d) (comparisonHelpers S G size (microInitial d G) p hp) ≤ helperSpan S := by
      rw [← helperEmbed_zero S]
      exact helper_distance_bound S _ _
    have hzero : joinConfig (zeroConfig d) (0 : ℝ) = zeroConfig (d + 1) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [zeroConfig]
    rw [Nat.cast_zero, hzero] at bound
    change travelCost (zeroConfig (d + 1)) vs ≤ _
    change travelCost (zeroConfig (d + 1)) vs ≤ (lineCost 0 (p :: ps) : ℝ) +
      η / (h : ℝ) * microAuxCost S G size (microInitial d G) es +
      helperSpan S * ((outerReplies G size (microInitial d G) es).length + 1)
    nlinarith

def SetTrace.castRequests {Y a Q R} (P : SetTrace Y a Q) (heq : Q = R) : SetTrace Y a R where
  points := P.points
  start_mem := P.start_mem
  admissible := heq ▸ P.admissible

@[simp] theorem SetTrace.castRequests_cost {Y a Q R} (P : SetTrace Y a Q) (heq : Q = R) :
    (P.castRequests heq).cost = P.cost := rfl

end GeneralizedKServer.TowerLowerBound

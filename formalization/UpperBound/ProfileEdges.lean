module

public import UpperBound.ProfileGeometry
public import UpperBound.CategoryBudget
public import UpperBound.SelectorLocal

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Actual lifted category couplings for the selector hierarchy -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.Moments
universe u v
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]
variable {T : Type v} [Fintype T]

def anchors (req : T → Cross X) (i : Fin k) : Finset (X i) :=
  Finset.univ.filter (fun p => ∃ a, Sigma.mk i p ∈ req a)

omit [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] in
theorem mem_anchors (req : T → Cross X) (a : T) (i : Fin k) (p : X i)
    (hp : Sigma.mk i p ∈ req a) : p ∈ anchors req i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨a, hp⟩⟩

omit [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] in
theorem anchors_card (req : T → Cross X) (hw : ∀ a, (req a).card ≤ D) (i : Fin k) :
    (anchors req i).card ≤ D * Fintype.card T := by
  have h : (anchors req i).card ≤ (Finset.univ.biUnion req).card := by
    apply Finset.card_le_card_of_injOn (Sigma.mk i)
    · intro p hp
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ha⟩
    · intro p _ q _ he
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  calc
    _ ≤ (Finset.univ.biUnion req).card := h
    _ ≤ ∑ a : T, (req a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : T, D := Finset.sum_le_sum (fun a _ => hw a)
    _ = _ := by simp [Nat.mul_comm]

omit [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] in
theorem anchors_total (req : T → Cross X) (hw : ∀ a, (req a).card ≤ D) :
    (∑ i, (anchors req i).card) ≤ D * Fintype.card T := by
  have hsub : Finset.univ.sigma (anchors req) ⊆ Finset.univ.biUnion req := by
    intro p hp
    obtain ⟨_, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ha⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sigma] at hc
  exact hc.trans (Finset.card_biUnion_le.trans (by
    simpa [Nat.mul_comm] using! Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset T)) => hw a)))

theorem category_bound {F : ℕ} (S : DyadicScales X) {m : ℕ} (hm : 0 < m)
    {v w : Profile S m} {μ ν : FiniteLaw (Config X)} (hv : Compatible S μ v) (hw : Compatible S ν w)
    (j : S.Level) (hj : distance S v w < S.radius j)
    (B : ∀ i, Finset (Balls S j i)) (hB : (∑ i, (B i).card) ≤ D * F)
    (Γ : ℝ) (hΓ : CategoryBound k D Γ F) :
    (μ.map (categories S j B)).totalVariation (ν.map (categories S j B)) ≤ Reference.eta m * Γ := by
  have hprod := hΓ (fun i => (B i).card) hB
  exact (category_variation S hv hw j hj B).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Reference.eta_pos hm).le)

/-- Every required edge coupling is constructed from maximal category coupling
and fiber lifting; it is not an assumption of the selector theorem. -/
theorem exists_edge {F : ℕ} (S : DyadicScales X) {m : ℕ} (hm : 0 < m)
    (loc : T → Profile S m) (req : T → Cross X) (hwidth : ∀ a, (req a).card ≤ D)
    (hcard : Fintype.card T ≤ F)
    (μ : T → FiniteLaw (Config X)) (hμ : ∀ a, Compatible S (μ a) (loc a))
    (Γ : ℝ) (hΓ : CategoryBound k D Γ F)
    (R : ℝ) (hR : R = 0 ∨ ∃ j : S.Level, R = S.radius j)
    (a b : T) (hab : distance S (loc a) (loc b) ≤ R) :
    ∃ G : Coupling (μ a) (μ b),
      G.joint.mass (fun xy => ¬ SelectorGluing.EdgeGood req R xy.1 xy.2) ≤ Reference.eta m * Γ := by
  have hΓ0 : 0 ≤ Γ := hΓ.nonneg
  rcases radius_cut S R hR with hall | ⟨j, hj, hcut⟩
  · refine ⟨Coupling.prod (μ a) (μ b), ?_⟩
    have hg (x y : Config X) : SelectorGluing.EdgeGood req R x y :=
      fun _ i p _ => ⟨fun _ => hall i (y i) p, fun _ => hall i (x i) p⟩
    simp only [hg, not_true_eq_false, FiniteLaw.mass, if_false, Finset.sum_const_zero]
    exact mul_nonneg (Reference.eta_pos hm).le hΓ0
  · let B : ∀ i, Finset (Balls S j i) := fun i =>
      (anchors req i).image (FiniteBalls.mk (S.radius j) (S.radius_pos j).le)
    have hB : (∑ i, (B i).card) ≤ D * F :=
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        show (B i).card ≤ (anchors req i).card from Finset.card_image_le)).trans
          ((anchors_total req hwidth).trans (Nat.mul_le_mul_left D hcard))
    let f := categories S j B
    let C := Coupling.maximal ((μ a).map f) ((μ b).map f)
    obtain ⟨G, hG⟩ := Coupling.exists_category_lift (μ a) (μ b) f f C
    refine ⟨G, ?_⟩
    have hmatch (x y : Config X) (he : f x = f y) : SelectorGluing.EdgeGood req R x y := by
      intro t i p hp
      have hpB : FiniteBalls.mk (S.radius j) (S.radius_pos j).le p ∈ B i :=
        Finset.mem_image.mpr ⟨p, mem_anchors req t i p hp, rfl⟩
      have hi := FiniteBalls.category_match_anchor (S.radius_pos j).le (B i) hpB
        (show FiniteBalls.category (S.radius_pos j).le (B i) (x i) =
          FiniteBalls.category (S.radius_pos j).le (B i) (y i) from congrFun he i)
      rw [hcut i (x i) p, hcut i (y i) p] at hi
      exact hi
    have hb := G.joint.mass_mono (fun xy (hn : ¬ SelectorGluing.EdgeGood req R xy.1 xy.2) => show f xy.1 ≠ f xy.2 from fun he => hn (hmatch _ _ he))
    have he := congrArg (fun law => law.mass (fun xy => xy.1 ≠ xy.2)) hG
    try dsimp only at he
    rw [FiniteLaw.mass_map] at he
    change G.joint.mass (fun xy => f xy.1 ≠ f xy.2) = C.joint.mass (fun xy => xy.1 ≠ xy.2) at he
    rw [he] at hb
    exact hb.trans ((Coupling.maximal_mismatch _ _).le.trans
      (category_bound S hm (hμ a) (hμ b) j (hab.trans_lt hj) B hB Γ hΓ))

end GeneralizedKServer.UpperBound.Moments

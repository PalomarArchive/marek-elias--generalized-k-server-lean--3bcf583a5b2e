module

public import UpperBound.Hierarchy
public import UpperBound.FiberCoupling
public import UpperBound.LabelExtension
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Local selector realizations by binary gluing

The joint configurations need not be Lipschitz. Only the request literals they
serve are propagated, and only those literal assignments are extended.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.SelectorGluing
universe u v
variable {T : Type u} [Fintype T] [PseudoMetricSpace T] [IsUltrametricDist T]
variable {k : ℕ} {X : Fin k → Type v} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

def EdgeGood (req : T → Cross X) (R : ℝ) (x y : Config X) : Prop :=
  ∀ a i (p : X i), Sigma.mk i p ∈ req a →
    (dist (x i) p ≤ 2 * R ↔ dist (y i) p ≤ 2 * R)

def Good (req : T → Cross X) (S : Finset T) (hS : S.Nonempty) (r : T)
    (z : T → Config X) : Prop :=
  (∀ a ∈ S, ∀ i (p : X i), Sigma.mk i p ∈ req a → z a i = p →
    dist (z r i) p ≤ 2 * Hierarchy.radius S hS) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ i (p q : X i), Sigma.mk i p ∈ req a →
    Sigma.mk i q ∈ req b → z a i = p → z b i = q → dist p q ≤ 2 * dist a b)

def glue (L : Finset T) (z w : T → Config X) : T → Config X := fun a => if a ∈ L then z a else w a

omit [Fintype T] [IsUltrametricDist T] [∀ i, Fintype (X i)] in
theorem good_glue (req : T → Cross X) {S L R : Finset T}
    (hS : S.Nonempty) (hL : L.Nonempty) (hR : R.Nonempty)
    (hd : Disjoint L R) (hu : L ∪ R = S)
    (hc : ∀ a ∈ L, ∀ b ∈ R, dist a b = Hierarchy.radius S hS)
    {r s : T} (hr : r ∈ L) (_hs : s ∈ R) {z w : T → Config X}
    (hz : Good req L hL r z) (hw : Good req R hR s w)
    (he : EdgeGood req (Hierarchy.radius S hS) (z r) (w s)) :
    Good req S hS r (glue L z w) := by
  have hLS : L ⊆ S := fun a ha => hu ▸ Finset.mem_union_left R ha
  have hRS : R ⊆ S := fun a ha => hu ▸ Finset.mem_union_right L ha
  have hRL := Hierarchy.radius_mono hL hS hLS
  have hRR := Hierarchy.radius_mono hR hS hRS
  have hn {a : T} (ha : a ∈ R) : a ∉ L := fun h => Finset.disjoint_left.mp hd h ha
  have reach (a : T) (ha : a ∈ S) (i : Fin k) (p : X i)
      (hp : Sigma.mk i p ∈ req a) (hap : glue L z w a i = p) :
      dist (z r i) p ≤ 2 * Hierarchy.radius S hS := by
    have ha' : a ∈ L ∨ a ∈ R := Finset.mem_union.mp (hu ▸ ha)
    rcases ha' with haL | haR
    · have h := hz.1 a haL i p hp (by simpa [glue, haL] using! hap)
      linarith
    · apply (he a i p hp).mpr
      have h := hw.1 a haR i p hp (by simpa [glue, hn haR] using! hap)
      linarith
  refine ⟨?_, ?_⟩
  · intro a ha i p hp hap
    simpa [glue, hr] using! reach a ha i p hp hap
  · intro a ha b hb i p q hp hq hap hbq
    have ha' : a ∈ L ∨ a ∈ R := Finset.mem_union.mp (hu ▸ ha)
    have hb' : b ∈ L ∨ b ∈ R := Finset.mem_union.mp (hu ▸ hb)
    rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
    · exact hz.2 a haL b hbL i p q hp hq
        (by simpa [glue, haL] using! hap) (by simpa [glue, hbL] using! hbq)
    · rw [hc a haL b hbR]
      exact (dist_triangle_max p (z r i) q).trans (max_le
        (by simpa only [dist_comm] using! reach a ha i p hp hap) (reach b hb i q hq hbq))
    · rw [dist_comm a b, hc b hbL a haR]
      exact (dist_triangle_max p (z r i) q).trans (max_le
        (by simpa only [dist_comm] using! reach a ha i p hp hap) (reach b hb i q hq hbq))
    · exact hw.2 a haR b hbR i p q hp hq
        (by simpa [glue, hn haR] using! hap) (by simpa [glue, hn hbR] using! hbq)

/-- Each binary join spends one edge-disagreement budget. -/
theorem exists_good_law (req : T → Cross X) (μ : T → FiniteLaw (Config X)) (δ : ℝ)
    (edge : ∀ (S : Finset T) (hS : S.Nonempty) (a b : T), a ∈ S → b ∈ S →
      ∃ G : Coupling (μ a) (μ b),
        G.joint.mass (fun xy => ¬ EdgeGood req (Hierarchy.radius S hS) xy.1 xy.2) ≤ δ)
    (S : Finset T) (hS : S.Nonempty) :
    ∃ r ∈ S, ∃ π : FiniteLaw (T → Config X),
      (∀ a ∈ S, π.map (fun z => z a) = μ a) ∧
      π.mass (fun z => ¬ Good req S hS r z) ≤ (S.card - 1 : ℝ) * δ := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hcard : 1 < S.card
    · obtain ⟨L, R, hL, hR, hd, hu, hcL, hcR, hc⟩ := Hierarchy.exists_split hS hcard
      obtain ⟨r, hr, πL, hmL, hbL⟩ := ih L.card (by omega) L hL rfl
      obtain ⟨s, hs, πR, hmR, hbR⟩ := ih R.card (by omega) R hR rfl
      have hLS : L ⊆ S := fun a ha => hu ▸ Finset.mem_union_left R ha
      have hRS : R ⊆ S := fun a ha => hu ▸ Finset.mem_union_right L ha
      obtain ⟨G, hG⟩ := edge S hS r s (hLS hr) (hRS hs)
      let G' : Coupling (πL.map (fun z => z r)) (πR.map (fun z => z s)) :=
        { joint := G.joint, fst := G.fst.trans (hmL r hr).symm,
          snd := G.snd.trans (hmR s hs).symm }
      obtain ⟨J, hJ⟩ := Coupling.exists_category_lift πL πR (fun z => z r) (fun z => z s) G'
      let π := J.joint.map (fun zw => glue L zw.1 zw.2)
      have ml (a : T) (ha : a ∈ L) : π.map (fun z => z a) = μ a := by
        change (J.joint.map _).map _ = _
        rw [FiniteLaw.map_map]
        have he : (fun zw : (T → Config X) × (T → Config X) => glue L zw.1 zw.2 a) =
            (fun z : T → Config X => z a) ∘ Prod.fst := by funext zw; simp [glue, ha]
        change J.joint.map (fun zw => glue L zw.1 zw.2 a) = _
        rw [he, ← FiniteLaw.map_map, J.fst, hmL a ha]
      have mr (a : T) (ha : a ∈ R) : π.map (fun z => z a) = μ a := by
        have hnL : a ∉ L := fun h => Finset.disjoint_left.mp hd h ha
        change (J.joint.map _).map _ = _
        rw [FiniteLaw.map_map]
        have he : (fun zw : (T → Config X) × (T → Config X) => glue L zw.1 zw.2 a) =
            (fun z : T → Config X => z a) ∘ Prod.snd := by funext zw; simp [glue, hnL]
        change J.joint.map (fun zw => glue L zw.1 zw.2 a) = _
        rw [he, ← FiniteLaw.map_map, J.snd, hmR a ha]
      refine ⟨r, hLS hr, π, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp (hu ▸ ha) with h | h
        · exact ml a h
        · exact mr a h
      · let E : Fin 3 → ((T → Config X) × (T → Config X)) → Prop :=
          ![fun zw => ¬ Good req L hL r zw.1,
            fun zw => ¬ Good req R hR s zw.2,
            fun zw => ¬ EdgeGood req (Hierarchy.radius S hS) (zw.1 r) (zw.2 s)]
        have hincl (zw : (T → Config X) × (T → Config X))
            (hz : ¬ Good req S hS r (glue L zw.1 zw.2)) : ∃ i, E i zw := by
          by_contra hh
          have hl : Good req L hL r zw.1 := by by_contra h; exact hh ⟨0, h⟩
          have hr' : Good req R hR s zw.2 := by by_contra h; exact hh ⟨1, h⟩
          have he : EdgeGood req (Hierarchy.radius S hS) (zw.1 r) (zw.2 s) := by
            by_contra h; exact hh ⟨2, h⟩
          exact hz (good_glue req hS hL hR hd hu hc hr hs hl hr' he)
        have h0 : J.joint.mass (E 0) = πL.mass (fun z => ¬ Good req L hL r z) := by
          simpa only [FiniteLaw.mass_map] using! congrArg
            (fun law => law.mass (fun z => ¬ Good req L hL r z)) J.fst
        have h1 : J.joint.mass (E 1) = πR.mass (fun z => ¬ Good req R hR s z) := by
          simpa only [FiniteLaw.mass_map] using! congrArg
            (fun law => law.mass (fun z => ¬ Good req R hR s z)) J.snd
        have h2 : J.joint.mass (E 2) = G.joint.mass
            (fun xy => ¬ EdgeGood req (Hierarchy.radius S hS) xy.1 xy.2) := by
          rw [← show J.joint.map (Prod.map (fun z => z r) (fun z => z s)) = G.joint from hJ,
            FiniteLaw.mass_map]; rfl
        have hbound := (J.joint.mass_mono hincl).trans (J.joint.mass_union_le E)
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hbound
        simp only [Fin.sum_univ_zero, add_zero] at hbound
        change _ ≤ J.joint.mass (E 0) + (J.joint.mass (E 1) + J.joint.mass (E 2)) at hbound
        rw [h0, h1, h2] at hbound
        have hcard' : (L.card : ℝ) + R.card = S.card := by
          exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)
        change (J.joint.map _).mass _ ≤ _
        rw [FiniteLaw.mass_map]
        rw [hn] at hcard'
        have htotal := congrArg (fun t : ℝ => t * δ) hcard'
        nlinarith
    · obtain ⟨a, ha⟩ := hS
      have hsingle : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => by
        by_contra hba
        have hh : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, Ne.symm hba⟩
        omega⟩
      subst S
      refine ⟨a, Finset.mem_singleton_self a, (μ a).map (fun x _ => x), ?_, ?_⟩
      · intro b hb
        have hab : b = a := Finset.mem_singleton.mp hb
        subst b
        rw [FiniteLaw.map_map]
        exact (μ a).map_id
      · have hg (x : Config X) : Good req {a} (Finset.singleton_nonempty a) a (fun _ => x) := by
          constructor
          · intro b hb i p _ hp
            have hab := Finset.mem_singleton.mp hb
            subst b
            simp only [Hierarchy.radius_singleton, mul_zero, hp, dist_self, le_refl]
          · intro b hb c hc i p q _ _ hp hq
            have hab := Finset.mem_singleton.mp hb
            have hac := Finset.mem_singleton.mp hc
            subst b; subst c
            have hpq : p = q := hp.symm.trans hq
            simp [hpq]
        rw [FiniteLaw.mass_map, ← hn]
        simp only [hg, not_true_eq_false, FiniteLaw.mass, if_false, Finset.sum_const_zero,
          Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, le_refl]

end GeneralizedKServer.UpperBound.SelectorGluing

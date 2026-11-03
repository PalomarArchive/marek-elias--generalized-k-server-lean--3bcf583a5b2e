module

public import UpperBound.PoolKernel
public import UpperBound.ProductCouplings
public import UpperBound.SelectorLocal

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Retaining represented literals under the full joint kernel -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

namespace FiniteLaw
variable {A B : Type*} [Fintype A] [Fintype B]

theorem bind_support (p : FiniteLaw A) (K : A → FiniteLaw B) (b : B) (hb : p.bind K b ≠ 0) :
    ∃ a, p a ≠ 0 ∧ K a b ≠ 0 := by
  by_contra! h
  apply hb
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : p a = 0
  · simp [ha]
  · simp [h a ha]

theorem mass_one_of_support (p : FiniteLaw A) (E : A → Prop) (h : ∀ a, p a ≠ 0 → E a) :
    p.mass E = 1 := by
  rw [← p.total]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : p a = 0
  · simp [ha]
  · simp [h a ha]

theorem mass_pos_support (p : FiniteLaw A) (E : A → Prop) (hE : p.mass E = 1)
    (a : A) (ha : p a ≠ 0) : E a := by
  by_contra hn
  have hz : p.mass (fun a => ¬ E a) = 0 := by rw [mass_compl, hE]; ring
  exact ha (p.prob_zero_of_mass_zero hz hn)

theorem pi_support {I : Type*} [Fintype I] [DecidableEq I] {T : I → Type*} [∀ i, Fintype (T i)]
    (p : ∀ i, FiniteLaw (T i)) (z : ∀ i, T i) (hz : pi p z ≠ 0) (i : I) : p i (z i) ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ _)

end FiniteLaw

namespace MovingPools
universe u
variable {k D P : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

abbrev Pool (X : Fin k → Type u) (P : ℕ) := ∀ i, Fin P → X i

def projectedLaw (A : Pool X P) (μ : JointLaw X) : JointLaw X :=
  applyCoordinateKernels μ (fun i => PoolKernel.law (A i))

theorem projectedLaw_formula (A : Pool X P) (μ : JointLaw X) (z : Config X) :
    projectedLaw A μ z = ∑ x, μ x * ∏ i, PoolKernel.law (A i) (x i) (z i) := rfl

def retained (A : Pool X P) (R : Cross X) : Cross X :=
  R.filter (fun p => ∃ j, A p.1 j = p.2)

theorem product_fix_literal (A : Pool X P) (x z : Config X) (p : Sigma X)
    (hx : x p.1 = p.2) (hp : ∃ j, A p.1 j = p.2)
    (hz : FiniteLaw.pi (fun i => PoolKernel.law (A i) (x i)) z ≠ 0) : z p.1 = p.2 := by
  have h := FiniteLaw.pi_support _ z hz p.1
  obtain ⟨j, hj⟩ := hp
  rw [hx, ← hj, PoolKernel.law_fix] at h
  by_contra hn
  apply h
  simp [FiniteLaw.pure_apply, hj, hn]

theorem product_serves_retained (A : Pool X P) (R : Cross X) (x : Config X)
    (hx : Serves x (retained A R)) :
    (FiniteLaw.pi (fun i => PoolKernel.law (A i) (x i))).mass (fun z => Serves z (retained A R)) = 1 := by
  apply FiniteLaw.mass_one_of_support
  intro z hz
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, hp, product_fix_literal A x z p hx (Finset.mem_filter.mp hp).2 hz⟩

theorem retained_mass_le (A : Pool X P) (μ : JointLaw X) (R : Cross X) :
    μ.mass (fun x => Serves x (retained A R)) ≤ (projectedLaw A μ).mass (fun z => Serves z (retained A R)) := by
  rw [FiniteLaw.mass_eq_expect]
  change μ.expect _ ≤ (μ.bind (fun x => FiniteLaw.pi (fun i => PoolKernel.law (A i) (x i)))).mass _
  rw [FiniteLaw.mass_bind]
  apply μ.expect_mono
  intro x
  by_cases hx : Serves x (retained A R)
  · simp [hx, product_serves_retained A R x hx]
  · simp only [hx, if_false]
    exact FiniteLaw.mass_nonneg _ _

omit [NeZero P] [∀ i, MetricSpace (X i)] in
theorem lost_service_bound (A : Pool X P) (μ : JointLaw X) (R : Cross X) {θ : ℝ}
    (hθ : 0 ≤ θ) (hcover : ∀ i r, θ ≤ (μ.map (fun x => x i)) r → ∃ j, A i j = r) :
    μ.mass (fun x => Serves x R) ≤ μ.mass (fun x => Serves x (retained A R)) + R.card * θ := by
  let bad : R → Config X → Prop := fun p x => x p.val.1 = p.val.2 ∧ ¬ ∃ j, A p.val.1 j = p.val.2
  have he : ∀ x, Serves x R → Serves x (retained A R) ∨ ∃ p : R, bad p x := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := hx
    by_cases ha : ∃ j, A p.1 j = p.2
    · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, ha⟩, hx⟩
    · exact Or.inr ⟨⟨p, hp⟩, hx, ha⟩
  have hb (p : R) : μ.mass (bad p) ≤ θ := by
    by_cases ha : ∃ j, A p.val.1 j = p.val.2
    · have hf : bad p = fun _ => False := by funext x; simp [bad, ha]
      rw [hf, FiniteLaw.mass_false]
      exact hθ
    · have hm : (μ.map (fun x => x p.val.1)) p.val.2 < θ := lt_of_not_ge (fun h => ha (hcover _ _ h))
      have hle : μ.mass (bad p) ≤ μ.mass (fun x => x p.val.1 = p.val.2) := μ.mass_mono (fun _ h => h.1)
      exact hle.trans hm.le
  calc
    _ ≤ μ.mass (fun x => Serves x (retained A R) ∨ ∃ p : R, bad p x) := μ.mass_mono he
    _ ≤ μ.mass (fun x => Serves x (retained A R)) + μ.mass (fun x => ∃ p : R, bad p x) := μ.mass_or_le _ _
    _ ≤ μ.mass (fun x => Serves x (retained A R)) + ∑ p : R, μ.mass (bad p) :=
      add_le_add_right (μ.mass_union_le bad) _
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∑ _p : R, θ := Finset.sum_le_sum (fun p _ => hb p)
        _ = _ := by simp

theorem projected_service (A : Pool X P) (μ : JointLaw X) (r : Request X D) {θ : ℝ}
    (hθ : 0 ≤ θ) (hcover : ∀ i y, θ ≤ (μ.map (fun x => x i)) y → ∃ j, A i j = y)
    (hs : μ.mass (fun x => Serves x r.options) = 1) :
    1 - D * θ ≤ (projectedLaw A μ).mass (fun z => Serves z (retained A r.options)) := by
  have hl := lost_service_bound A μ r.options hθ hcover
  have hr := retained_mass_le A μ r.options
  have hc : (r.options.card : ℝ) ≤ D := by exact_mod_cast r.card_le
  have hm := mul_le_mul_of_nonneg_right hc hθ
  rw [hs] at hl
  linarith

theorem retained_nonempty (A : Pool X P) (μ : JointLaw X) (r : Request X D) {θ : ℝ}
    (hθ : 0 ≤ θ) (hcover : ∀ i y, θ ≤ (μ.map (fun x => x i)) y → ∃ j, A i j = y)
    (hs : μ.mass (fun x => Serves x r.options) = 1) (hsmall : (D : ℝ) * θ < 1) :
    (retained A r.options).Nonempty := by
  by_contra hn
  have hh := projected_service A μ r hθ hcover hs
  rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hh
  simp only [not_serves_empty, FiniteLaw.mass_false] at hh
  linarith

end MovingPools
end GeneralizedKServer.UpperBound

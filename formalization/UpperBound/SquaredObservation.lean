module

public import UpperBound.Observations
public import UpperBound.ReferenceHysteresis

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite conditional squared errors and innovations

The observation maps, not the hidden variables, are adapted. Weighted formulas
include zero-probability observation classes.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.FiniteLaw
universe u v w
variable {Ω : Type u} [Fintype Ω] {O : Type v} [Fintype O] {P : Type w} [Fintype P]

theorem square_error (μ : FiniteLaw Ω) (f : Ω → ℝ) (q : ℝ) :
    μ.expect (fun x => (f x - q) ^ 2) = μ.expect (fun x => (f x) ^ 2) - (μ.expect f) ^ 2 + (μ.expect f - q) ^ 2 := by
  have he : (fun x => (f x - q) ^ 2) = (fun x => (f x) ^ 2 - (2 * q) * f x + q ^ 2) := by
    funext x; ring
  rw [he, expect_add, expect_sub, expect_mul, expect_const]
  ring

theorem expect_Icc (μ : FiniteLaw Ω) {f : Ω → ℝ} (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    0 ≤ μ.expect f ∧ μ.expect f ≤ 1 :=
  ⟨μ.expect_nonneg h₀, (μ.expect_mono h₁).trans_eq (μ.expect_const 1)⟩

/-- An observed reference can be averaged inside its conditioning class. -/
theorem observed_square_error (μ : FiniteLaw Ω) (obs : Ω → O) (f : Ω → ℝ) (q : O → ℝ) :
    μ.expect (fun x => (f x - q (obs x)) ^ 2) =
      (μ.map obs).expect (fun o => (μ.fiber obs o).expect (fun x => (f x - q o) ^ 2)) := by
  have hf (o : O) : μ.map obs o * (μ.fiber obs o).expect (fun x => (f x - q o) ^ 2) =
      μ.map obs o * (μ.fiber obs o).expect (fun x => (f x - q (obs x)) ^ 2) := by
    rw [weighted_fiber_expect, weighted_fiber_expect]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp_all
  symm
  calc
    _ = (μ.map obs).expect (fun o => (μ.fiber obs o).expect (fun x => (f x - q (obs x)) ^ 2)) := by
      unfold expect
      exact Finset.sum_congr rfl (fun o _ => hf o)
    _ = _ := μ.total_expectation obs _

theorem weighted_refinement (μ : FiniteLaw Ω) (coarse : Ω → O) (fine : Ω → P)
    (href : Refines coarse fine) (f : Ω → ℝ) (h : O → ℝ) :
    μ.expect (fun x => h (coarse x) * (μ.fiber fine (fine x)).expect f) =
      μ.expect (fun x => h (coarse x) * (μ.fiber coarse (coarse x)).expect f) := by
  rw [μ.weighted_total_expectation coarse f h]
  obtain ⟨forget, rfl⟩ := href
  exact μ.weighted_total_expectation fine f (h ∘ forget)

/-- The weighted squared-innovation identity, without an adaptedness condition
on `f`. Taking `q = 0` gives the conditional-energy increase. -/
theorem innovation_identity (μ : FiniteLaw Ω) (coarse : Ω → O) (fine : Ω → P)
    (href : Refines coarse fine) (f : Ω → ℝ) (q : O → ℝ) :
    μ.expect (fun x => ((μ.fiber fine (fine x)).expect f - q (coarse x)) ^ 2) =
      μ.expect (fun x => ((μ.fiber coarse (coarse x)).expect f - q (coarse x)) ^ 2) +
      μ.expect (fun x => ((μ.fiber fine (fine x)).expect f - (μ.fiber coarse (coarse x)).expect f) ^ 2) := by
  let a : O → ℝ := fun o => (μ.fiber coarse o).expect f
  let p : Ω → ℝ := fun x => (μ.fiber fine (fine x)).expect f
  have hcross : μ.expect (fun x => (a (coarse x) - q (coarse x)) * (p x - a (coarse x))) = 0 := by
    simp only [mul_sub, expect_sub]
    exact sub_eq_zero.mpr (μ.weighted_refinement coarse fine href f (fun o => a o - q o))
  change μ.expect (fun x => (p x - q (coarse x)) ^ 2) = _
  calc
    _ = μ.expect (fun x => (a (coarse x) - q (coarse x)) ^ 2 + (p x - a (coarse x)) ^ 2 +
        2 * ((a (coarse x) - q (coarse x)) * (p x - a (coarse x)))) := by
      congr 1; funext x; ring
    _ = _ := by rw [expect_add, expect_add, expect_mul, hcross]; ring

/-- The same reference update decreases conditional hidden squared error by
at least `3η²/4` per change. Conditional variance cancels exactly. -/
theorem observed_reference_drop (μ : FiniteLaw Ω) (obs : Ω → O) (f : Ω → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) {m : ℕ} (hm : 0 < m)
    (q : O → Reference.Grid m) :
    (3 / 4 : ℝ) * Reference.eta m ^ 2 *
      μ.expect (fun x => Reference.changed ((μ.fiber obs (obs x)).expect f) (q (obs x))) +
      μ.expect (fun x => (f x - Reference.value (Reference.update ((μ.fiber obs (obs x)).expect f) (q (obs x)))) ^ 2) ≤
    μ.expect (fun x => (f x - Reference.value (q (obs x))) ^ 2) := by
  rw [observed_square_error μ obs f (fun o => Reference.value (Reference.update ((μ.fiber obs o).expect f) (q o))),
    observed_square_error μ obs f (fun o => Reference.value (q o))]
  rw [← expect_map μ obs (fun o => Reference.changed ((μ.fiber obs o).expect f) (q o))]
  rw [← expect_mul, ← expect_add]
  apply expect_mono
  intro o
  obtain ⟨h₀, h₁⟩ := (μ.fiber obs o).expect_Icc hf₀ hf₁
  have hd := Reference.square_drop hm h₀ h₁ (q o)
  rw [square_error, square_error]
  linarith

end GeneralizedKServer.UpperBound.FiniteLaw

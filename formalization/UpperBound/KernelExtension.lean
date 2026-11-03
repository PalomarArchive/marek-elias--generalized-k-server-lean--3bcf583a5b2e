module

public import UpperBound.Observations
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite enlargement by unobserved kernel randomness -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.FiniteLaw
universe u v w z
variable {Ω : Type u} {S : Type v} {O : Type w} {X : Type z}
variable [Fintype Ω] [Fintype S] [Fintype O] [Fintype X]

def extendKernel (P : FiniteLaw Ω) (K : Ω → FiniteLaw S) : FiniteLaw (Ω × S) where
  prob ws := P ws.1 * K ws.1 ws.2
  nonneg ws := mul_nonneg (P.nonneg _) ((K ws.1).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, FiniteLaw.total]

theorem extendKernel_expect (P : FiniteLaw Ω) (K : Ω → FiniteLaw S) (f : Ω × S → ℝ) :
    (P.extendKernel K).expect f = P.expect (fun ω => (K ω).expect (fun s => f (ω, s))) := by
  simp [expect, extendKernel, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem extendKernel_fst (P : FiniteLaw Ω) (K : Ω → FiniteLaw S) :
    (P.extendKernel K).map Prod.fst = P := by
  apply ext_expect
  intro f
  rw [expect_map, extendKernel_expect]
  simp

theorem extendKernel_observation (P : FiniteLaw Ω) (K : Ω → FiniteLaw S) (obs : Ω → O) :
    (P.extendKernel K).map (obs ∘ Prod.fst) = P.map obs := by
  rw [← map_map, extendKernel_fst]

theorem extendKernel_map (P : FiniteLaw Ω) (K : Ω → FiniteLaw S) (Z : Ω × S → X) :
    (P.extendKernel K).map Z = P.bind (fun ω => (K ω).map (fun s => Z (ω, s))) := by
  apply ext_expect
  intro f
  simp only [expect_map, extendKernel_expect, expect_bind]

/-- This equality is weighted by the observation mass, so impossible classes
are included without identifying two unrelated fallback conditional laws. -/
theorem extendKernel_conditional_weighted (P : FiniteLaw Ω) (K : Ω → FiniteLaw S)
    (obs : Ω → O) (Z : Ω × S → X) (o : O) (z : X) :
    P.map obs o * (P.extendKernel K).conditionalLaw (obs ∘ Prod.fst) o Z z =
      ∑ ω, if obs ω = o then P ω * ((K ω).map (fun s => Z (ω, s))) z else 0 := by
  rw [← extendKernel_observation P K obs]
  unfold conditionalLaw
  rw [map_apply ((P.extendKernel K).fiber (obs ∘ Prod.fst) o) Z z, Finset.mul_sum]
  simp only [mul_ite, mul_zero, map_mul_fiber, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ho : obs ω = o
  · simp only [Function.comp_apply, ho, if_true, extendKernel]
    rw [map_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : Z (ω, s) = z <;> simp [hz]
  · simp [ho]

theorem extendKernel_conditional (P : FiniteLaw Ω) (K : Ω → FiniteLaw S)
    (obs : Ω → O) (Z : Ω × S → X) (o : O) (ho : P.map obs o ≠ 0) :
    (P.extendKernel K).conditionalLaw (obs ∘ Prod.fst) o Z =
      (P.fiber obs o).bind (fun ω => (K ω).map (fun s => Z (ω, s))) := by
  ext z
  apply mul_left_cancel₀ ho
  rw [extendKernel_conditional_weighted, bind_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← mul_assoc, map_mul_fiber]
  split <;> simp_all

theorem fiber_zero_off (P : FiniteLaw Ω) (obs : Ω → O) (o : O) (ho : P.map obs o ≠ 0)
    (ω : Ω) (hω : obs ω ≠ o) : P.fiber obs o ω = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left ho
  rw [map_mul_fiber, if_neg hω]

theorem extendKernel_posterior (P : FiniteLaw Ω) (K : Ω → FiniteLaw S)
    (obs : Ω → O) (Z : Ω × S → X) (J : O → Ω → FiniteLaw X)
    (hJ : ∀ ω, (K ω).map (fun s => Z (ω, s)) = J (obs ω) ω)
    (o : O) (ho : P.map obs o ≠ 0) :
    (P.extendKernel K).conditionalLaw (obs ∘ Prod.fst) o Z = (P.fiber obs o).bind (J o) := by
  rw [extendKernel_conditional P K obs Z o ho]
  ext z
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : obs ω = o
  · dsimp only
    rw [hJ ω, hω]
  · rw [fiber_zero_off P obs o ho ω hω]
    simp

end GeneralizedKServer.UpperBound.FiniteLaw

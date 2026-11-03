module

public import UpperBound.Coupling

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Finite observations and conditional laws

An observation is a map on the underlying finite probability space. Conditioning
on an impossible observation uses the original law as a normalized fallback;
all weighted identities include those rows and prove they contribute zero.
Hidden random variables need not be adapted to the observations.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound

universe u v w z
variable {Ω : Type u} {O : Type v} {P : Type w} {A : Type z}
variable [Fintype Ω] [Fintype O] [Fintype P] [Fintype A]

namespace FiniteLaw

theorem weighted_fiber_expect (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (f : Ω → ℝ) :
    p.map obs o * (p.fiber obs o).expect f =
      ∑ ω, if obs ω = o then p ω * f ω else 0 := by
  simp only [expect, Finset.mul_sum, ← mul_assoc, p.map_mul_fiber, ite_mul, zero_mul]

theorem total_expectation (p : FiniteLaw Ω) (obs : Ω → O) (f : Ω → ℝ) :
    (p.map obs).expect (fun o => (p.fiber obs o).expect f) = p.expect f := by
  rw [← expect_bind, bind_fiber]

theorem total_expectation_on_samples (p : FiniteLaw Ω) (obs : Ω → O) (f : Ω → ℝ) :
    p.expect (fun ω => (p.fiber obs (obs ω)).expect f) = p.expect f := by
  rw [← expect_map p obs (fun o => (p.fiber obs o).expect f)]
  exact p.total_expectation obs f

/-- The tower identity also holds after multiplying by an observed quantity. -/
theorem weighted_total_expectation (p : FiniteLaw Ω) (obs : Ω → O) (f : Ω → ℝ) (h : O → ℝ) :
    p.expect (fun ω => h (obs ω) * (p.fiber obs (obs ω)).expect f) =
      p.expect (fun ω => h (obs ω) * f ω) := by
  rw [← expect_map p obs (fun o => h o * (p.fiber obs o).expect f)]
  change (∑ o, p.map obs o * (h o * (p.fiber obs o).expect f)) = _
  simp_rw [mul_left_comm (p.map obs _) (h _) _, p.weighted_fiber_expect,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [expect, mul_left_comm]

def conditionalLaw (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (X : Ω → A) : FiniteLaw A :=
  (p.fiber obs o).map X

omit [Fintype O] in
theorem conditionalLaw_expect (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (X : Ω → A) (f : A → ℝ) :
    (p.conditionalLaw obs o X).expect f = (p.fiber obs o).expect (fun ω => f (X ω)) :=
  (p.fiber obs o).expect_map X f

theorem total_conditionalLaw (p : FiniteLaw Ω) (obs : Ω → O) (X : Ω → A) :
    (p.map obs).bind (fun o => p.conditionalLaw obs o X) = p.map X := by
  unfold conditionalLaw
  rw [← bind_map, bind_fiber]

/-- Refinement means that the coarser observation is a function of the finer one. -/
def Refines (coarse : Ω → O) (fine : Ω → P) : Prop := ∃ forget : P → O, coarse = forget ∘ fine

theorem tower_weighted (p : FiniteLaw Ω) (coarse : Ω → O) (fine : Ω → P)
    (href : Refines coarse fine) (o : O) (f : Ω → ℝ) :
    p.map coarse o * (p.fiber coarse o).expect (fun ω => (p.fiber fine (fine ω)).expect f) =
      p.map coarse o * (p.fiber coarse o).expect f := by
  obtain ⟨forget, hforget⟩ := href
  rw [p.weighted_fiber_expect, p.weighted_fiber_expect]
  have h := p.weighted_total_expectation fine f (fun b => if forget b = o then 1 else 0)
  simpa only [expect, hforget, Function.comp_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero] using h

theorem tower (p : FiniteLaw Ω) (coarse : Ω → O) (fine : Ω → P)
    (href : Refines coarse fine) (o : O) (ho : p.map coarse o ≠ 0) (f : Ω → ℝ) :
    (p.fiber coarse o).expect (fun ω => (p.fiber fine (fine ω)).expect f) =
      (p.fiber coarse o).expect f :=
  mul_left_cancel₀ ho (p.tower_weighted coarse fine href o f)

/-- The true conditional joint law uses the *same* observation in both marginals. -/
def conditionalCoupling (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (X Y : Ω → A) :
    Coupling (p.conditionalLaw obs o X) (p.conditionalLaw obs o Y) where
  joint := (p.fiber obs o).map (fun ω => (X ω, Y ω))
  fst := by rw [map_map]; rfl
  snd := by rw [map_map]; rfl

omit [Fintype O] in
theorem conditionalCoupling_cost (p : FiniteLaw Ω) (obs : Ω → O) (o : O)
    (X Y : Ω → A) (d : A → A → ℝ) :
    (p.conditionalCoupling obs o X Y).cost d =
      (p.fiber obs o).expect (fun ω => d (X ω) (Y ω)) :=
  (p.fiber obs o).expect_map _ _

omit [Fintype O] in
theorem conditional_transport_le (p : FiniteLaw Ω) (obs : Ω → O) (o : O)
    (X Y : Ω → A) (d : A → A → ℝ) :
    W1 d (p.conditionalLaw obs o X) (p.conditionalLaw obs o Y) ≤
      (p.fiber obs o).expect (fun ω => d (X ω) (Y ω)) := by
  exact (transportCost_le d (p.conditionalCoupling obs o X Y)).trans_eq
    (p.conditionalCoupling_cost obs o X Y d)

/-- Average predictive transport is charged to true hidden movement.
Here `obs` is F_(t-1), `X` is X_(t-1), and `Y` is X_t. The second marginal
is predictive, not the posterior after the next observation. -/
theorem expected_predictive_transport_le (p : FiniteLaw Ω) (obs : Ω → O)
    (X Y : Ω → A) (d : A → A → ℝ) :
    (p.map obs).expect (fun o => W1 d (p.conditionalLaw obs o X) (p.conditionalLaw obs o Y)) ≤
      p.expect (fun ω => d (X ω) (Y ω)) := by
  exact ((p.map obs).expect_mono (fun o => p.conditional_transport_le obs o X Y d)).trans_eq
    (p.total_expectation obs _)

end FiniteLaw
end GeneralizedKServer.UpperBound

module

public import UpperBound.RefinedTowerFinite
import all AuditSupport

/-! # Checkpoint 5: literal numerical bounds and the actual finite-metric policy -/
public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.RefinedTowerAudit
open TowerLowerBound (tower tower_succ tower_zero)

example : tower 0 = 1 := rfl
example (n : ℕ) : tower (n + 1) = 2 ^ tower n := rfl
example : tower 4 = 65536 := by norm_num [tower_succ, tower_zero]

example {r : ℕ} (hr : 3 ≤ r) :
    SupportRecurrence.b r ≤ 2 ^ (SupportRecurrence.b (r - 1) ^ 2) :=
  SupportRecurrence.b_le_pow_square hr

example {k : ℕ} (hk : 2 ≤ k) : SupportRecurrence.b k ^ 3 ≤ tower (k + 2) :=
  SupportRecurrence.b_cube_le_tower hk

example {k : ℕ} (hk : 2 ≤ k) : SupportRecurrence.H k ^ 3 ≤ tower (k + 2) ^ 2 :=
  SupportRecurrence.H_cube_le_tower_square hk

example {k : ℕ} (hk : 2 ≤ k) : SupportRecurrence.F k ^ 2 ≤ tower (k + 3) :=
  SupportRecurrence.F_square_le_tower hk

-- Expand fnew completely: the estimate concerns the exact factor from checkpoint 4.
example {k : ℕ} (hk : 2 ≤ k) :
    163840000 * (4 ^ (6 * SupportRecurrence.F k * k + 1)) ^ 6 * k ^ 2 * 4 ^ k *
      (2 * SupportRecurrence.F k * (6 * SupportRecurrence.F k * k + 1) *
        (1 + 2 * SupportRecurrence.F k) ^ k) ^ 3 ≤ tower (k + 4) := by
  simpa only [RefinedParameters.fnew_formula (by omega : 0 < k)] using
    RefinedParameters.factor_le_tower hk

universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)]

example (hk : 2 ≤ k) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest (by omega : 0 < k)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (tower (k + 4) : ℝ) * P.cost s := refined_tower_finite_standard hk s

end GeneralizedKServer.UpperBound.RefinedTowerAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.refined_tower_finite_standard,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.H_cube_le_tower_square]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.SupportRecurrence.recurrence_add,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.growth_lower,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_mono,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.P_square_le_b,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.exponential_lower,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.P_step,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.four_P_le_square,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.coefficient_le_pow,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_le_pow_square,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_cube_le_tower,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.H_le_b_square,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.binary_length_bound,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.F_square_le_tower,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.hundred_mul_le_F,
    ``GeneralizedKServer.UpperBound.RefinedParameters.factor_le_pow_linear,
    ``GeneralizedKServer.UpperBound.RefinedParameters.factor_le_tower,
    ``GeneralizedKServer.UpperBound.RefinedClosure.finite_competitive,
    ``GeneralizedKServer.UpperBound.RefinedFiniteness.ultrametric_selection_finiteness]
  for name in required do
    unless state.visited.contains name do
      throwError "Refined tower dependency missing: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Refined tower axiom audit failed: {forbidden}"
  logInfo m!"Refined tower checkpoint 5 audit passed: {required.size} required ingredients; axioms {state.axioms}."

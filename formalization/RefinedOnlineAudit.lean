module

public import UpperBound.RefinedFinite
import all AuditSupport

/-! # Deterministic refinement checkpoint 4: actual online guarantee and interfaces -/
public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.RefinedOnlineAudit
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)]

-- The new constant is the literal expression (11)--(12), including the factor k in q.
example (hk : 0 < k) : RefinedParameters.fnew k =
    163840000 * (4 ^ (6 * SupportRecurrence.F k * k + 1)) ^ 6 * k ^ 2 * 4 ^ k *
      (2 * SupportRecurrence.F k * (6 * SupportRecurrence.F k * k + 1) *
        (1 + 2 * SupportRecurrence.F k) ^ k) ^ 3 := RefinedParameters.fnew_formula hk

-- No selector, conversion, finiteness or competitive certificate is an input.
example (hk : 0 < k) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧
      ∀ hist : List (Request X k),
        (∀ r ∈ hist, Set.InjOn Sigma.fst (↑r.options : Set (Sigma X))) →
        ∀ tr : Trace hist,
          (∑ t ∈ Finset.range hist.length, ∑ i,
            dist (A.pos (hist.take t) i) (A.pos (hist.take (t + 1)) i)) ≤
          (RefinedParameters.fnew k : ℝ) * travelCost s tr.path := by
  simpa only [StandardHistory, PartialStandard, algCost, historyCost, d1, Trace.cost] using!
    refined_finite hk s

-- Literal original-server tuple semantics: strict comparison from the same start,
-- one policy for every horizon, and no extra server coordinates introduced by coding.
example (hk : 0 < k) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest hk))),
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (RefinedParameters.fnew k : ℝ) * P.cost s := refined_finite_standard hk s

end GeneralizedKServer.UpperBound.RefinedOnlineAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.refined_finite_standard,
    ``GeneralizedKServer.UpperBound.RefinedParameters.fnew_formula]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.RefinedFiniteness.ultrametric_selection_finiteness,
    ``GeneralizedKServer.UpperBound.StandardGenerated.support_bound,
    ``GeneralizedKServer.UpperBound.Moments.exists_standard_selector,
    ``GeneralizedKServer.UpperBound.Moments.local_selection,
    ``GeneralizedKServer.UpperBound.Moments.exists_edge,
    ``GeneralizedKServer.UpperBound.MovingPools.retained_standard,
    ``GeneralizedKServer.UpperBound.MovingPools.codedCross_standard,
    ``GeneralizedKServer.UpperBound.MovingPools.coded_service,
    ``GeneralizedKServer.UpperBound.MovingConverter.standard_position_service,
    ``GeneralizedKServer.UpperBound.RefinedTransfer.online,
    ``GeneralizedKServer.UpperBound.RefinedTransfer.causal,
    ``GeneralizedKServer.UpperBound.MovingConverter.bayesian_movement,
    ``GeneralizedKServer.UpperBound.MovingConverter.deterministic_movement,
    ``GeneralizedKServer.UpperBound.RefinedParameters.selector_small,
    ``GeneralizedKServer.UpperBound.RefinedParameters.category,
    ``GeneralizedKServer.UpperBound.RefinedParameters.pool_size,
    ``GeneralizedKServer.UpperBound.RefinedParameters.six_C_H,
    ``GeneralizedKServer.UpperBound.HistoryObservation.supply_prefix,
    ``GeneralizedKServer.UpperBound.CanonicalOffline.cost,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.exists_law,
    ``GeneralizedKServer.UpperBound.RefinedClosure.law_bound,
    ``GeneralizedKServer.UpperBound.RefinedClosure.replay_cost,
    ``GeneralizedKServer.UpperBound.FiniteActionCompactness.exists_assignment,
    ``GeneralizedKServer.UpperBound.ActionPolicy.cost_congr,
    ``GeneralizedKServer.UpperBound.lazify_cost_le]
  for name in required do
    unless state.visited.contains name do
      throwError "Refined online dependency missing: {name}"
  let obsolete := #[``GeneralizedKServer.UpperBound.ultrametric_selection_finiteness,
    ``GeneralizedKServer.UpperBound.BalancedParameters.fsc,
    ``GeneralizedKServer.UpperBound.self_contained_arbitrary]
  for name in obsolete do
    if state.visited.contains name then
      throwError "Refined endpoint still depends on the original bound: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Refined online axiom audit failed: {forbidden}"
  logInfo m!"Refined online checkpoint 4 audit passed: {required.size} required ingredients; axioms {state.axioms}."

module

public import UpperBound.RefinedWeighted
import all AuditSupport

/-! # Final deterministic refinement audit: arbitrary spaces, weights and exact semantics -/
public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.RefinedFinalAudit
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

-- No finite/compact/countable-space or construction-certificate hypothesis.
-- The policy is chosen before the request word and the offline comparison path.
example (hk : 2 ≤ k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest (by omega : 0 < k)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (TowerLowerBound.tower (k + 4) : ℝ) * weightedTravelCost w s P.path :=
  refined_tower_standard_weighted hk w hw s

-- Restriction neither broadens nor narrows the intended request class.
example (S : ∀ i, Set (X i)) (σ : List (Request (Restricted.Space S) k)) :
    (∀ r ∈ Restricted.liftWord S σ, Set.InjOn Sigma.fst (↑r.options : Set (Sigma X))) ↔
    (∀ r ∈ σ, Set.InjOn Sigma.fst (↑r.options : Set (Sigma (Restricted.Space S)))) :=
  Restricted.liftWord_standard_iff S σ

-- Positive weights change distances but preserve the literal movement cost.
example (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) (xs : List (Config X)) :
    @travelCost k X (weightedMetrics w hw) s xs = weightedTravelCost w s xs :=
  scaled_travelCost w hw s xs

-- A concrete unbounded coordinate family is covered by the final theorem.
example : ∃ A : OnlineAlg (fun _ : Fin 2 => (0 : ℝ)) 2, IsLazy A ∧
    ∀ σ : List (Request (fun _ : Fin 2 => ℝ) 2), StandardHistory σ →
      ∀ P : Trace σ, algCost A σ ≤ (TowerLowerBound.tower 6 : ℝ) * P.cost (fun _ => 0) :=
  refined_tower_arbitrary (by decide) _

end GeneralizedKServer.UpperBound.RefinedFinalAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.refined_tower_standard_weighted,
    ``GeneralizedKServer.UpperBound.refined_tower_weighted_servers,
    ``GeneralizedKServer.UpperBound.refined_standard_weighted]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.refined_arbitrary,
    ``GeneralizedKServer.UpperBound.standard_finite_to_arbitrary,
    ``GeneralizedKServer.UpperBound.StandardArbitrary.finite_family,
    ``GeneralizedKServer.UpperBound.Restricted.liftWord_standard_iff,
    ``GeneralizedKServer.UpperBound.Restricted.liftRequest_standard_iff,
    ``GeneralizedKServer.UpperBound.FiniteRestriction.word_preimage,
    ``GeneralizedKServer.UpperBound.Restricted.optimum_eq,
    ``GeneralizedKServer.UpperBound.Restricted.restrict_comparison,
    ``GeneralizedKServer.UpperBound.Restricted.extend_cost,
    ``GeneralizedKServer.UpperBound.FiniteActionCompactness.exists_assignment,
    ``GeneralizedKServer.UpperBound.ActionPolicy.cost_congr,
    ``GeneralizedKServer.UpperBound.ActionPolicy.algorithm_lazy,
    ``GeneralizedKServer.UpperBound.RefinedClosure.finite_competitive,
    ``GeneralizedKServer.UpperBound.RefinedClosure.replay_cost,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.exists_law,
    ``GeneralizedKServer.UpperBound.RefinedTransfer.online,
    ``GeneralizedKServer.UpperBound.MovingConverter.bayesian_movement,
    ``GeneralizedKServer.UpperBound.MovingConverter.deterministic_movement,
    ``GeneralizedKServer.UpperBound.MovingPools.codedCross_standard,
    ``GeneralizedKServer.UpperBound.Moments.exists_standard_selector,
    ``GeneralizedKServer.UpperBound.RefinedFiniteness.ultrametric_selection_finiteness,
    ``GeneralizedKServer.UpperBound.StandardGenerated.support_bound,
    ``GeneralizedKServer.UpperBound.Flat.core_inter,
    ``GeneralizedKServer.UpperBound.Flat.core_image,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_le_pow_square,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_cube_le_tower,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.F_square_le_tower,
    ``GeneralizedKServer.UpperBound.RefinedParameters.factor_le_tower,
    ``GeneralizedKServer.UpperBound.scaled_algCost,
    ``GeneralizedKServer.UpperBound.scaled_traceCost,
    ``GeneralizedKServer.UpperBound.StandardRequests.weighted_cost,
    ``GeneralizedKServer.UpperBound.offline_lazification]
  for name in required do
    unless state.visited.contains name do
      throwError "Final refined endpoint dependency missing: {name}"
  let obsolete := #[``GeneralizedKServer.UpperBound.ultrametric_selection_finiteness,
    ``GeneralizedKServer.UpperBound.self_contained_arbitrary,
    ``GeneralizedKServer.UpperBound.fsc_standard_weighted]
  for name in obsolete do
    if state.visited.contains name then
      throwError "Final refined endpoint still uses an original-bound endpoint: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Final refined axiom audit failed: {forbidden}"
  logInfo m!"Final refined checkpoint 6 audit passed: {required.size} required ingredients; axioms {state.axioms}."

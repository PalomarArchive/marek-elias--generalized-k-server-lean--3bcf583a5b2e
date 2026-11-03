module

public import TowerLowerBound
public import UpperBound
public import Lean.Util.CollectAxioms
import all AuditSupport

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Independent compatibility check of the two endpoint models

The upper-bound policy on real lines is interpreted in the lower-bound model.
Every feasible lower-bound comparator becomes an upper-bound comparator with
exactly the same cost. In particular, the two proved endpoints imply the
ordering of their constants through their algorithmic statements.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.CombinedAudit

variable {k : ℕ}

theorem distance_eq (x y : TowerLowerBound.Config k) : UpperBound.d1 x y = TowerLowerBound.d1 x y := by
  simp only [UpperBound.d1, TowerLowerBound.d1, Real.dist_eq]

def policy (hk : 0 < k) (A : UpperBound.OnlineAlg (TowerLowerBound.zeroConfig k) k) :
    TowerLowerBound.OnlineAlg k where
  pos := UpperBound.StandardRequests.position hk A
  initial := UpperBound.StandardRequests.initial hk A
  legal := UpperBound.StandardRequests.legal hk A

theorem policy_cost (hk : 0 < k) (A : UpperBound.OnlineAlg (TowerLowerBound.zeroConfig k) k)
    (σ : List (TowerLowerBound.Request k)) :
    TowerLowerBound.algCost (policy hk A) σ = UpperBound.algCost A (σ.map (UpperBound.tupleRequest hk)) := by
  simp only [TowerLowerBound.algCost, TowerLowerBound.historyCost, policy,
    UpperBound.algCost, UpperBound.historyCost, List.length_map, ← List.map_take,
    UpperBound.StandardRequests.position, distance_eq]

def trace (hk : 0 < k) {σ : List (TowerLowerBound.Request k)} (P : TowerLowerBound.Trace σ) (hP : P.Feasible) :
    UpperBound.Trace (σ.map (UpperBound.tupleRequest hk)) where
  path := List.ofFn fun t : Fin σ.length => P.pos t.succ
  legal := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i h₁ h₂
    have hi : i < σ.length := by simpa using! h₂
    have h := (UpperBound.serves_tupleCross (P.pos (Fin.succ ⟨i, hi⟩)) (σ.get ⟨i, hi⟩)).mpr
      (hP.2 ⟨i, hi⟩)
    simpa only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map] using! h

theorem trace_cost (hk : 0 < k) {σ : List (TowerLowerBound.Request k)}
    (P : TowerLowerBound.Trace σ) (hP : P.Feasible) :
    (trace hk P hP).cost (TowerLowerBound.zeroConfig k) = P.cost := by
  change UpperBound.travelCost (TowerLowerBound.zeroConfig k) (List.ofFn fun t : Fin σ.length => P.pos t.succ) = _
  rw [← hP.1, UpperBound.travelCost_ofFn]
  simp only [TowerLowerBound.Trace.cost, distance_eq]

/-- This is the upper theorem stated entirely in the lower library's model:
arbitrary real positions, the same zero start, all words and all feasible traces,
and no additive constant. -/
theorem upper_bound_in_lower_model (hk : 0 < k) :
    ∃ A : TowerLowerBound.OnlineAlg k, ∀ (σ : List (TowerLowerBound.Request k)) (P : TowerLowerBound.Trace σ),
      P.Feasible → TowerLowerBound.algCost A σ ≤ (UpperBound.BalancedParameters.fsc k : ℝ) * P.cost := by
  obtain ⟨A, _, hA⟩ := UpperBound.fsc_arbitrary hk (TowerLowerBound.zeroConfig k)
  refine ⟨policy hk A, fun σ P hP => ?_⟩
  rw [policy_cost]
  simpa only [trace_cost] using! hA (σ.map (UpperBound.tupleRequest hk)) (trace hk P hP)

/-- The existence and impossibility results apply to the same problem. This
proof uses both endpoint theorems, rather than comparing their formulas. -/
theorem lower_le_upper (hk : 2 ≤ k) : TowerLowerBound.H k ≤ UpperBound.BalancedParameters.fsc k := by
  obtain ⟨A, hA⟩ := upper_bound_in_lower_model (show 0 < k by omega)
  by_contra h
  have hgap : (UpperBound.BalancedParameters.fsc k : ℝ) < (TowerLowerBound.H k : ℝ) := by
    exact_mod_cast lt_of_not_ge h
  apply TowerLowerBound.full_line_H_lower_bound k hk A (UpperBound.BalancedParameters.fsc k) (by positivity) hgap
  exact ⟨0, fun σ P hP => by simpa using! hA σ P hP⟩

theorem tower_le_upper (hk : 3 ≤ k) : TowerLowerBound.tower k ≤ UpperBound.BalancedParameters.fsc k :=
  (TowerLowerBound.tower_le_H k hk).trans (lower_le_upper (by omega))

/-- The refined tower upper bound in the exact lower-bound model. -/
theorem refined_upper_bound_in_lower_model (hk : 2 ≤ k) :
    ∃ A : TowerLowerBound.OnlineAlg k, ∀ (σ : List (TowerLowerBound.Request k)) (P : TowerLowerBound.Trace σ),
      P.Feasible → TowerLowerBound.algCost A σ ≤ (TowerLowerBound.tower (k + 4) : ℝ) * P.cost := by
  obtain ⟨A, _, hA⟩ := UpperBound.refined_tower_arbitrary hk (TowerLowerBound.zeroConfig k)
  have hk' : 0 < k := by omega
  refine ⟨policy hk' A, fun σ P hP => ?_⟩
  rw [policy_cost]
  have hstd : UpperBound.StandardHistory (σ.map (UpperBound.tupleRequest hk')) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact UpperBound.PartialStandard.tuple x
  simpa only [trace_cost] using! hA (σ.map (UpperBound.tupleRequest hk')) hstd (trace hk' P hP)

/-- Compare the actual impossibility/existence statements, not just their formulas. -/
theorem lower_le_refined_upper (hk : 2 ≤ k) : TowerLowerBound.H k ≤ TowerLowerBound.tower (k + 4) := by
  obtain ⟨A, hA⟩ := refined_upper_bound_in_lower_model hk
  by_contra h
  have hgap : (TowerLowerBound.tower (k + 4) : ℝ) < (TowerLowerBound.H k : ℝ) := by
    exact_mod_cast lt_of_not_ge h
  apply TowerLowerBound.full_line_H_lower_bound k hk A (TowerLowerBound.tower (k + 4)) (Nat.cast_nonneg _) hgap
  exact ⟨0, fun σ P hP => by simpa using! hA σ P hP⟩

end GeneralizedKServer.CombinedAudit

#print axioms GeneralizedKServer.CombinedAudit.upper_bound_in_lower_model
#print axioms GeneralizedKServer.CombinedAudit.lower_le_upper

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoints := #[``GeneralizedKServer.CombinedAudit.lower_le_upper,
    ``GeneralizedKServer.CombinedAudit.lower_le_refined_upper]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.TowerLowerBound.full_line_H_lower_bound,
    ``GeneralizedKServer.UpperBound.fsc_arbitrary,
    ``GeneralizedKServer.UpperBound.refined_tower_arbitrary,
    ``GeneralizedKServer.UpperBound.RefinedParameters.factor_le_tower,
    ``GeneralizedKServer.CombinedAudit.policy_cost,
    ``GeneralizedKServer.CombinedAudit.trace_cost]
  for name in required do
    unless state.visited.contains name do
      throwError "Combined semantic audit dependency missing: {name}"
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if Name.isPrefixOf `GeneralizedKServer.CombinedAudit (privateToUserName name)
    then some name else none
  unless !roots.isEmpty do
    throwError "No combined-audit declarations were found."
  let (_, allState) ← liftCoreM <| (roots.forM ProjectAudit.collect).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := allState.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Combined semantic axiom audit failed: {forbidden}"
  logInfo m!"Combined semantic audit passed: {roots.length} declarations, original and refined endpoints, exact online and offline costs; axioms {allState.axioms}."

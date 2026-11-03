module

public import TowerLowerBound
public import Lean.Util.CollectAxioms
import all AuditSupport

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Audit every project declaration, including private helper dependencies.
Logical axioms are allowed; admitted proofs and custom axioms fail the check.
The public endpoints instantiate the full construction. The semantic check below
also spells out (F) with serving vertices and coordinate sums, so the audit checks
the intended statement as well as the transitive logical assumptions. -/

open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound.Audit

/-- Independently expanded statement (F), derived from the public endpoint.
No support, feasibility, trace-cost, or online-cost abbreviation occurs in its
conclusion. This checks the semantics and the order of all quantifiers. -/
theorem literal_finite_support_statement (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : OnlineAlg k) (c β : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
        ∃ (σ : List (Fin k → ℝ)) (x : Fin (σ.length + 1) → Fin k → ℝ),
          (∀ r ∈ σ, ∀ i, r i ∈ M i) ∧
          (∀ i, x 0 i = 0) ∧
          (∀ t : Fin σ.length, ∃ i, x t.succ i = σ.get t i) ∧
          (∀ t i, x t i ∈ M i) ∧
          c * (∑ t : Fin σ.length, ∑ i, |x t.castSucc i - x t.succ i|) + β <
            ∑ t ∈ Finset.range σ.length,
              ∑ i, |A.pos (σ.take t) i - A.pos (σ.take (t + 1)) i| := by
  obtain ⟨M, hzero, defeats⟩ := finite_support_lower_bound k hk ε hε
  refine ⟨M, hzero, ?_⟩
  intro A c β hc hratio
  obtain ⟨σ, P, requests, feasible, violation⟩ := defeats A c β hc hratio
  exact ⟨σ, P.pos, requests, fun i => congrFun feasible.1.1 i,
    feasible.1.2, feasible.2, violation⟩

/-- Extract a literal violating trace from the competitiveness predicate. -/
private theorem literal_violation {k : ℕ} (A : OnlineAlg k) (c : ℝ)
    (bad : ¬ Competitive A c) (β : ℝ) :
    ∃ (σ : List (Fin k → ℝ)) (x : Fin (σ.length + 1) → Fin k → ℝ),
      (∀ i, x 0 i = 0) ∧
      (∀ t : Fin σ.length, ∃ i, x t.succ i = σ.get t i) ∧
      c * (∑ t : Fin σ.length, ∑ i, |x t.castSucc i - x t.succ i|) + β <
        ∑ t ∈ Finset.range σ.length,
          ∑ i, |A.pos (σ.take t) i - A.pos (σ.take (t + 1)) i| := by
  classical
  have witness : ∃ (σ : List (Request k)) (P : Trace σ),
      P.Feasible ∧ c * P.cost + β < algCost A σ := by
    by_contra h
    apply bad
    refine ⟨β, fun σ P hP => ?_⟩
    exact le_of_not_gt (fun violation => h ⟨σ, P, hP, violation⟩)
  obtain ⟨σ, P, feasible, violation⟩ := witness
  exact ⟨σ, P.pos, fun i => congrFun feasible.1 i, feasible.2, violation⟩

/-- The full-line theorem for an arbitrary raw function of finite histories.
Only zero start and legal service are assumed about the function: no laziness,
finite support, computability, or construction contract is present. -/
theorem literal_full_line_H_statement (k : ℕ) (hk : 2 ≤ k)
    (a : List (Fin k → ℝ) → Fin k → ℝ)
    (initial : ∀ i, a [] i = 0)
    (legal : ∀ hist r, ∃ i, a (hist ++ [r]) i = r i)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (H k : ℝ)) (β : ℝ) :
    ∃ (σ : List (Fin k → ℝ)) (x : Fin (σ.length + 1) → Fin k → ℝ),
      (∀ i, x 0 i = 0) ∧
      (∀ t : Fin σ.length, ∃ i, x t.succ i = σ.get t i) ∧
      c * (∑ t : Fin σ.length, ∑ i, |x t.castSucc i - x t.succ i|) + β <
        ∑ t ∈ Finset.range σ.length,
          ∑ i, |a (σ.take t) i - a (σ.take (t + 1)) i| := by
  let A : OnlineAlg k := ⟨a, funext initial, legal⟩
  exact literal_violation A c (full_line_H_lower_bound k hk A c hc hgap) β

theorem literal_full_line_tower_statement (k : ℕ) (hk : 3 ≤ k)
    (a : List (Fin k → ℝ) → Fin k → ℝ)
    (initial : ∀ i, a [] i = 0)
    (legal : ∀ hist r, ∃ i, a (hist ++ [r]) i = r i)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (tower k : ℝ)) (β : ℝ) :
    ∃ (σ : List (Fin k → ℝ)) (x : Fin (σ.length + 1) → Fin k → ℝ),
      (∀ i, x 0 i = 0) ∧
      (∀ t : Fin σ.length, ∃ i, x t.succ i = σ.get t i) ∧
      c * (∑ t : Fin σ.length, ∑ i, |x t.castSucc i - x t.succ i|) + β <
        ∑ t ∈ Finset.range σ.length,
          ∑ i, |a (σ.take t) i - a (σ.take (t + 1)) i| := by
  let A : OnlineAlg k := ⟨a, funext initial, legal⟩
  exact literal_violation A c (full_line_tower_lower_bound k hk A c hc hgap) β

/-- The universal algorithm quantifiers have actual inhabitants. -/
theorem finite_algorithms_nonempty (k : ℕ) (hk : 0 < k)
    (M : Fin k → Finset ℝ) (hzero : ∀ i, 0 ∈ M i) : Nonempty (FiniteOnlineAlg M) :=
  ⟨FiniteOnlineAlg.followRequests M hk hzero⟩

theorem full_line_lazy_algorithms_exist (k : ℕ) (hk : 0 < k) :
    ∃ A : OnlineAlg k, IsLazy A := by
  let A : OnlineAlg k :=
    { pos := fun hist => hist.getLast?.getD (zeroConfig k)
      initial := rfl
      legal := fun hist r => ⟨⟨0, hk⟩, by simp⟩ }
  exact ⟨lazify A, lazify_isLazy A⟩

end GeneralizedKServer.TowerLowerBound.Audit

#print axioms GeneralizedKServer.TowerLowerBound.lazify_cost_le
#print axioms GeneralizedKServer.TowerLowerBound.lazy_support
#print axioms GeneralizedKServer.TowerLowerBound.lazy_step
#print axioms GeneralizedKServer.TowerLowerBound.finite_prefix_certificate_defeats_competitive
#print axioms GeneralizedKServer.TowerLowerBound.uniform_certificates_imply_finite_support_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.competitive_iff_optCost
#print axioms GeneralizedKServer.TowerLowerBound.finite_minimum_attained
#print axioms GeneralizedKServer.TowerLowerBound.label_card
#print axioms GeneralizedKServer.TowerLowerBound.labelEquivCoords
#print axioms GeneralizedKServer.TowerLowerBound.topDiff_flipAt
#print axioms GeneralizedKServer.TowerLowerBound.comparisonBits_digit
#print axioms GeneralizedKServer.TowerLowerBound.request_ne
#print axioms GeneralizedKServer.TowerLowerBound.request_topDiff
#print axioms GeneralizedKServer.TowerLowerBound.phi_diag
#print axioms GeneralizedKServer.TowerLowerBound.phi_serves
#print axioms GeneralizedKServer.TowerLowerBound.phi_digit_local
#print axioms GeneralizedKServer.TowerLowerBound.phi_update_stable
#print axioms GeneralizedKServer.TowerLowerBound.phi_topDiff_stable
#print axioms GeneralizedKServer.TowerLowerBound.phi_update_topDiff_lt
#print axioms GeneralizedKServer.TowerLowerBound.phi_request_update_stable
#print axioms GeneralizedKServer.TowerLowerBound.outer_support_card
#print axioms GeneralizedKServer.TowerLowerBound.outer_comparison_count
#print axioms GeneralizedKServer.TowerLowerBound.outer_diameter_spec
#print axioms GeneralizedKServer.TowerLowerBound.outer_min_spacing_spec
#print axioms GeneralizedKServer.TowerLowerBound.outer_switch_pays
#print axioms GeneralizedKServer.TowerLowerBound.SetChasingRule.requests_take
#print axioms GeneralizedKServer.TowerLowerBound.SetChasingRule.initial_cost_eq_lineCost
#print axioms GeneralizedKServer.TowerLowerBound.SetChasingRule.length_le_cost
#print axioms GeneralizedKServer.TowerLowerBound.serving_splice_through_anchor
#print axioms GeneralizedKServer.TowerLowerBound.completed_episode_splice
#print axioms GeneralizedKServer.TowerLowerBound.double_episode_bound
#print axioms GeneralizedKServer.TowerLowerBound.outer_rule_certificate
#print axioms GeneralizedKServer.TowerLowerBound.set_chasing_prefix_bound
#print axioms GeneralizedKServer.TowerLowerBound.set_chasing_prefix_bound_for_size
#print axioms GeneralizedKServer.TowerLowerBound.embed_distance_bounds
#print axioms GeneralizedKServer.TowerLowerBound.embed_fine_bound
#print axioms GeneralizedKServer.TowerLowerBound.digitEmbed_injective
#print axioms GeneralizedKServer.TowerLowerBound.digitEmbed_diameter_attained
#print axioms GeneralizedKServer.TowerLowerBound.exists_scales
#print axioms GeneralizedKServer.TowerLowerBound.helper_correction_bound
#print axioms GeneralizedKServer.TowerLowerBound.Scales.moveFloor_pos
#print axioms GeneralizedKServer.TowerLowerBound.micro_request_spec
#print axioms GeneralizedKServer.TowerLowerBound.microStep_position
#print axioms GeneralizedKServer.TowerLowerBound.microCost_growth
#print axioms GeneralizedKServer.TowerLowerBound.tracking_lift
#print axioms GeneralizedKServer.TowerLowerBound.outer_comparison_extension_bound
#print axioms GeneralizedKServer.TowerLowerBound.blockwise_tracking_bound
#print axioms GeneralizedKServer.TowerLowerBound.lifted_prefix_bound
#print axioms GeneralizedKServer.TowerLowerBound.interaction_position
#print axioms GeneralizedKServer.TowerLowerBound.interaction_cost_eq
#print axioms GeneralizedKServer.TowerLowerBound.interaction_supported
#print axioms GeneralizedKServer.TowerLowerBound.exists_lifted_prefix_certificates
#print axioms GeneralizedKServer.TowerLowerBound.FiniteOnlineAlg.extend_cost
#print axioms GeneralizedKServer.TowerLowerBound.FiniteOnlineAlg.competitive_iff_finiteOptCost
#print axioms GeneralizedKServer.TowerLowerBound.FiniteOnlineAlg.followRequests
#print axioms GeneralizedKServer.TowerLowerBound.tower_add_one_le_N
#print axioms GeneralizedKServer.TowerLowerBound.tower_le_H
#print axioms GeneralizedKServer.TowerLowerBound.H_two_lt_tower_two
#print axioms GeneralizedKServer.TowerLowerBound.uniform_lazy_certificates
#print axioms GeneralizedKServer.TowerLowerBound.finite_support_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.finite_support_not_competitive
#print axioms GeneralizedKServer.TowerLowerBound.finite_metric_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.finite_metric_opt_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.full_line_H_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.full_line_H_opt_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.full_line_tower_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.full_line_tower_opt_lower_bound
#print axioms GeneralizedKServer.TowerLowerBound.Audit.literal_finite_support_statement
#print axioms GeneralizedKServer.TowerLowerBound.Audit.literal_full_line_H_statement
#print axioms GeneralizedKServer.TowerLowerBound.Audit.literal_full_line_tower_statement
#print axioms GeneralizedKServer.TowerLowerBound.Audit.finite_algorithms_nonempty
#print axioms GeneralizedKServer.TowerLowerBound.Audit.full_line_lazy_algorithms_exist

/-! Coverage of the actual construction in the main theorem's dependency closure.
This is separate from the axiom audit: it records that the concrete ingredients
occur in the proved endpoint, not merely elsewhere in the imported library. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.TowerLowerBound.full_line_tower_lower_bound
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.TowerLowerBound.finite_support_lower_bound,
    ``GeneralizedKServer.TowerLowerBound.uniform_lazy_certificates,
    ``GeneralizedKServer.TowerLowerBound.exists_lifted_prefix_certificates,
    ``GeneralizedKServer.TowerLowerBound.exists_scales,
    ``GeneralizedKServer.TowerLowerBound.set_chasing_prefix_bound,
    ``GeneralizedKServer.TowerLowerBound.outer_rule_certificate,
    ``GeneralizedKServer.TowerLowerBound.completed_episode_splice,
    ``GeneralizedKServer.TowerLowerBound.phi_digit_local,
    ``GeneralizedKServer.TowerLowerBound.embed_distance_bounds,
    ``GeneralizedKServer.TowerLowerBound.helper_correction_bound,
    ``GeneralizedKServer.TowerLowerBound.tracking_lift,
    ``GeneralizedKServer.TowerLowerBound.lifted_prefix_bound,
    ``GeneralizedKServer.TowerLowerBound.interaction_position,
    ``GeneralizedKServer.TowerLowerBound.microCost_growth,
    ``GeneralizedKServer.TowerLowerBound.Scales.moveFloor_pos,
    ``GeneralizedKServer.TowerLowerBound.finite_prefix_certificate_defeats_competitive,
    ``GeneralizedKServer.TowerLowerBound.lazify_cost_le,
    ``GeneralizedKServer.TowerLowerBound.tower_le_H]
  for name in required do
    unless state.visited.contains name do
      throwError "Main theorem construction dependency missing: {name}"
  logInfo m!"Main theorem construction audit passed: {required.size} required ingredients in its dependency closure."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if Name.isPrefixOf `GeneralizedKServer.TowerLowerBound (privateToUserName name)
    then some name else none
  unless !roots.isEmpty do
    throwError "No project declarations were found by the axiom audit."
  let (_, state) ← liftCoreM <| (roots.forM ProjectAudit.collect).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Project axiom audit failed: {forbidden}"
  logInfo m!"Project axiom audit passed: {roots.length} declarations; axioms {state.axioms}."

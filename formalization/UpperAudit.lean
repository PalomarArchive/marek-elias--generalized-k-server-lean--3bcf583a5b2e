module

public import UpperBound
public import Lean.Util.CollectAxioms
import all AuditSupport

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
Checkpoints 1--8 audit. Baseline and self-contained refined bounds, finite and
arbitrary metric spaces, positive weights, and strict lazy service are proved
without construction contracts. Audit their literal semantics and construction
dependencies, along with every current declaration's transitive axioms.
-/

namespace GeneralizedKServer.UpperBound.Audit

universe u
variable {k D : ℕ} {X : Fin k → Type u}

theorem requests_nonempty (hk : 0 < k) (hD : 0 < D) (s : Config X) :
    Nonempty (Request X D) := by
  classical
  exact ⟨⟨{⟨⟨0, hk⟩, s ⟨0, hk⟩⟩}, Finset.singleton_nonempty _, by simpa using! hD⟩⟩

theorem policies_nonempty (s : Config X) : Nonempty (OnlineAlg s D) := ⟨followRequests s⟩

theorem horizon_policies_nonempty (s : Config X) (T : ℕ) : Nonempty (HorizonAlg s D T) :=
  ⟨(followRequests s).restrict T⟩

theorem horizon_policies_finite [∀ i, Finite (X i)] (s : Config X) (T : ℕ) :
    Finite (HorizonAlg s D T) := inferInstance

theorem lazy_policies_exist (s : Config X) : ∃ A : OnlineAlg s D, IsLazy A :=
  ⟨lazify (followRequests s), lazify_isLazy _⟩

theorem feasible_comparators_exist (s : Config X) (σ : List (Request X D)) :
    Nonempty (Trace σ) := ⟨responseTrace s σ⟩

/-- The strict zero-cost clause is active even on a nonempty word. -/
theorem initial_service_cost_zero [∀ i, MetricSpace (X i)] (s : Config X)
    (r : Request X D) (hr : Serves s r.options) {A : OnlineAlg s D} {c : ℝ}
    (hA : StrictCompetitive A c) (n : ℕ) : algCost A (List.replicate n r) = 0 := by
  have h : ∀ q ∈ List.replicate n r, Serves s q.options := by
    intro q hq
    have := List.eq_of_mem_replicate hq
    subst q
    exact hr
  exact strictCompetitive_zero_cost hA (stationaryTrace s _ h) (stationaryTrace_cost s _ h)

noncomputable def coin : FiniteLaw Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

/-- Equal coordinate marginals do not determine a joint law. -/
theorem correlated_law_is_not_product : (Coupling.diagonal coin).joint ≠ coin.prod coin := by
  intro h
  have heq := congrArg (fun law : FiniteLaw (Bool × Bool) => law (false,true)) h
  norm_num [Coupling.diagonal, FiniteLaw.map_apply, FiniteLaw.prod, coin, Fintype.sum_bool] at heq

/-- Revealing a stationary hidden bit changes its posterior without moving it. -/
theorem predictive_is_not_revealed_posterior :
    coin.conditionalLaw (fun _ : Bool => ()) () id ≠ coin.conditionalLaw id true id := by
  intro h
  have heq := congrArg (fun law : FiniteLaw Bool => law false) h
  norm_num [FiniteLaw.conditionalLaw, FiniteLaw.fiber, FiniteLaw.condition,
    FiniteLaw.conditionWith, FiniteLaw.mass, FiniteLaw.map_apply, coin, Fintype.sum_bool] at heq

section Finiteness
universe v w
variable {T : Type v} [PseudoMetricSpace T] {Λ : Type w}
variable [∀ i, MetricSpace (X i)]

/-- An empty geometric cross is a genuine infeasible one-label constraint. -/
theorem empty_cross_infeasible (loc : Λ → T) (req : Λ → Cross X) (a : Λ) (ha : req a = ∅) :
    ¬ SelectionFeasible loc req {a} := by
  classical
  rintro ⟨f, hf, hs⟩
  have h := hs a (Finset.mem_singleton_self a)
  rw [ha] at h
  exact not_serves_empty _ h

/-- Zero pseudodistance does not discard either of two contradictory labels. -/
theorem zero_distance_conflicting_pins {Y : Type u} [MetricSpace Y]
    (s t : T) (hst : dist s t = 0) (x y : Y) (hxy : x ≠ y) :
    ¬ SelectionFeasible (X := fun _ : Fin 1 => Y) (fun b : Bool => if b then t else s)
      (fun b => {⟨0, if b then y else x⟩}) Finset.univ := by
  classical
  rintro ⟨f, hf, hs⟩
  have hx : f s 0 = x := by simpa [Serves] using! hs false (Finset.mem_univ false)
  have hy : f t 0 = y := by simpa [Serves] using! hs true (Finset.mem_univ true)
  have h := hf s t 0
  rw [hx, hy, hst] at h
  exact hxy (dist_le_zero.mp h)

variable [IsUltrametricDist T] [∀ i, IsUltrametricDist (X i)] [Fintype Λ]

/-- Independent expansion of the finiteness endpoint: original labels, original
target values, coordinate distance inequalities and the exact symbolic bound. -/
theorem finiteness_literal (base : Config X) (loc : Λ → T) (req : Λ → Cross X)
    (hwidth : ∀ a, (req a).card ≤ D)
    (himpossible : ¬ ∃ f : T → ((i : Fin k) → X i),
      (∀ s t i, dist (f s i) (f t i) ≤ dist s t) ∧
      ∀ a, ∃ p ∈ req a, f (loc a) p.1 = p.2) :
    ∃ J : Finset Λ, J.card ≤ Constants.H k D ^ Constants.H k D ∧
      ¬ ∃ f : T → ((i : Fin k) → X i),
        (∀ s t i, dist (f s i) (f t i) ≤ dist s t) ∧
        ∀ a ∈ J, ∃ p ∈ req a, f (loc a) p.1 = p.2 := by
  have hn : ¬ SelectionFeasible loc req Finset.univ := by
    simpa only [SelectionFeasible, CoordinateNonexpansive, Serves, Finset.mem_univ, forall_const] using! himpossible
  simpa only [SelectionFeasible, CoordinateNonexpansive, Serves, Constants.F] using!
    ultrametric_selection_finiteness base loc req hwidth hn

end Finiteness

section Converter
variable [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]
open scoped BigOperators

/-- The selector quantifiers explicitly cover every compatible joint law,
with one map for all requests, and exact pinning at every configuration. -/
theorem selector_literal (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (hD : 0 < D)
    (base : Config X) (ε Γ : ℝ) (hε : 0 ≤ ε) (hΓ : CategoryBound k D Γ)
    (hsmall : (Constants.F k D : ℝ) * ε + (2 * Constants.F k D - 2 : ℝ) * (1 / m) * Γ < 1) :
    ∃ A : Moments.Profile S m → Config X,
      (∀ v w i, dist (A v i) (A w i) ≤ 2 * Moments.distance S v w) ∧
      (∀ v (μ : JointLaw X) (R : Cross X), R.card ≤ D →
        (∀ a, |μ.expect (Moments.feature S a) - Reference.value (v a)| ≤ 1 / m) →
        1 - ε ≤ μ.mass (fun x => ∃ p ∈ R, x p.1 = p.2) → ∃ p ∈ R, A v p.1 = p.2) ∧
      ∀ x, A (Moments.diracProfile S m x) = x := by
  obtain ⟨A, hl, hs, hd⟩ := Moments.exists_selector S hm hD base ε Γ hε hΓ
    (by simpa only [Reference.eta, one_div] using! hsmall)
  refine ⟨A, hl, ?_, hd⟩
  intro v μ R hw hc hm'
  exact hs v R ⟨hw, μ, (by simpa only [Moments.Compatible, Moments.moment, Reference.eta, one_div] using! hc), hm'⟩

/-- The implemented state machine returns exactly the positions used by both
movement theorems, for every history and every supplied-law function. -/
theorem baseline_rule_position (hD : 0 < D) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hist : List (Request X D)) :
    ((baselineRule hD x₀).run x₀ supply hist).2 =
      baselinePosition hD x₀ (fun t => supply (hist.take t)) hist.length :=
  congrArg Prod.snd (Moments.converter_run _ x₀ supply hist)

/-- Independent expansion of the deterministic endpoint's physical movement. -/
theorem deterministic_literal (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X)
    (h₀ : μ 0 = FiniteLaw.pure x₀) (N : ℕ) :
    (∑ t ∈ Finset.range N, ∑ i, dist (baselinePosition hD x₀ μ t i) (baselinePosition hD x₀ μ (t + 1) i)) ≤
      (2 : ℝ) ^ (k + 3) * k * Constants.m k D *
        ∑ t ∈ Finset.range N, W1 (fun x y : Config X => ∑ i, dist (x i) (y i)) (μ t) (μ (t + 1)) :=
  baseline_C_R hD x₀ μ h₀ N

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

/-- The right side charges hidden movement, not posterior Wasserstein variation.
There is no adaptedness assumption on the hidden process. -/
theorem bayesian_literal (hD : 0 < D) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N, ∑ i,
      dist (baselinePosition hD x₀ (Features.posteriors P obs Y ω) t i)
        (baselinePosition hD x₀ (Features.posteriors P obs Y ω) (t + 1) i)) ≤
      (64 / 3 : ℝ) * k * 2 ^ k * (Constants.m k D : ℝ) ^ 2 *
        P.expect (fun ω => ∑ t ∈ Finset.range N, ∑ i, dist (Y t ω i) (Y (t + 1) ω i)) :=
  baseline_C_U hD x₀ P obs Y href h₀ N

/-- Revealing observations cannot incur even an additive movement cost when
all hidden states remain at the known start. -/
theorem stationary_hidden_cost_zero (hD : 0 < D) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N,
      d1 (baselinePosition hD x₀ (Features.posteriors P obs (fun _ _ => x₀) ω) t)
        (baselinePosition hD x₀ (Features.posteriors P obs (fun _ _ => x₀) ω) (t + 1))) = 0 := by
  apply le_antisymm
  · have h := baseline_C_U hD x₀ P obs (fun _ _ => x₀) href (fun _ => rfl) N
    simpa only [d1_self, Finset.sum_const_zero, FiniteLaw.expect_const, mul_zero] using! h
  · exact P.expect_nonneg (fun ω => Finset.sum_nonneg (fun t _ => d1_nonneg _ _))

end Converter

section Tracker
open scoped BigOperators
open PosteriorTracker OrderedPotential TrackerWeights

/-- Coincident names retain both ranks in the potential. -/
theorem tracker_duplicate_names : potential (fun _ : Fin 2 => (0 : ℝ)) 1 = 3 / 2 := by
  norm_num [potential, value, sorted, Fin.sum_univ_two, alpha, denom]

/-- Returning to the initial pool does not erase the cost of intermediate moves. -/
theorem tracker_round_trip_charged :
    finalPool (fun _ : Fin 1 => (0 : ℝ)) [(0, 1), (0, 0)] = (fun _ => 0) ∧
      traceCost (fun _ : Fin 1 => (0 : ℝ)) [(0, 1), (0, 0)] = 2 := by
  constructor
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [finalPool]
  · norm_num [traceCost, Real.dist_eq]

theorem tracker_stationary_zero {Y : Type*} [MetricSpace Y] [Fintype Y]
    {θ : ℝ} (hθ : 0 < θ) (x₀ : Y)
    {Ω O : Type*} [Fintype Ω] [Fintype O] (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N,
      stepCost hθ x₀ (Features.posteriors P obs (fun _ _ => x₀) ω) t) = 0 :=
  prefix_zero_cost hθ x₀ P obs (fun _ _ => x₀) href (fun _ => rfl) N (by simp)

end Tracker

section MovingPools
variable {Y : Type*} [MetricSpace Y] [Fintype Y] {P : ℕ} [NeZero P]

omit [NeZero P] in
theorem fixed_target_finite : Finite (QuantizedPools.Target Y P) := inferInstance
noncomputable def fixed_target_metric : MetricSpace (QuantizedPools.Target Y P) := inferInstance
omit [NeZero P] in
theorem fixed_target_ultrametric : IsUltrametricDist (QuantizedPools.Target Y P) := inferInstance

/-- All auxiliary points, including those outside the image, decode at a
coincident pool to its single physical position. -/
theorem coincident_pool_decode (a : Y) (n : ℕ) (p : QuantizedPools.Target Y P) :
    QuantizedPools.decode (fun _ _ => a) n p = a := rfl

omit [NeZero P] in
theorem coincident_names_same_code (A : ℕ → Fin P → Y) (h₀ : ∀ i j, A 0 i = A 0 j)
    (n : ℕ) (i j : Fin P) : QuantizedPools.code A n i = QuantizedPools.code A n j ↔ A n i = A n j :=
  QuantizedPools.code_eq_iff A h₀ n i j

theorem quantizer_return_to_zero (s : DistanceQuantizer.State) :
    (DistanceQuantizer.step s 0).value = 0 := by
  have h := DistanceQuantizer.step_bounds s 0 le_rfl
  linarith

theorem represented_point_round_trip (A : ℕ → Fin P → Y) (h₀ : ∀ i j, A 0 i = A 0 j)
    (n : ℕ) (j : Fin P) : QuantizedPools.decode A n (QuantizedPools.encode A n (A n j)) = A n j :=
  QuantizedPools.decode_encode A h₀ n _ ⟨j, rfl⟩

end MovingPools

section Closure
open scoped BigOperators
variable [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)]

/-- An unconditional endpoint in raw history functions, against every original
serving path from the same start; there is no additive term or horizon input. -/
theorem baseline_literal (hk : 0 < k) (hD : 0 < D) (s : Config X) :
    ∃ a : List (Request X D) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ p ∈ r.options, a (hist ++ [r]) p.1 = p.2) ∧
      ∀ (σ : List (Request X D)) (p : Fin (σ.length + 1) → Config X),
        p 0 = s → (∀ t : Fin σ.length, ∃ q ∈ (σ.get t).options, p t.succ q.1 = q.2) →
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (Constants.factor k D : ℝ) * (∑ t : Fin σ.length, ∑ i, dist (p t.castSucc i) (p t.succ i)) :=
  (instanceTarget_iff_literal s _).mp (baseline_finite_instance hk hD s)

/-- The policy supplied by the complete theorem also satisfies the zero-OPT case. -/
theorem baseline_zero_optimum (hk : 0 < k) (hD : 0 < D) (s : Config X) :
    ∃ A : OnlineAlg s D, StrictCompetitive A (Constants.factor k D) ∧
      ∀ σ, optCost s σ = 0 → algCost A σ = 0 := by
  obtain ⟨A, hA⟩ := baseline_finite_instance hk hD s
  exact ⟨A, hA, fun _ hσ => strictCompetitive_zero_optimum (by positivity) hA hσ⟩

variable [∀ i, Fintype (X i)] {s : Config X} {C δ : ℝ}

omit [∀ i, Finite (X i)] in
theorem restart_zero_start (F : BudgetRemoval.Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) :
    (BudgetRemoval.algorithm F hC hδ hgap).pos [] = s ∧
      BudgetRemoval.total (BudgetRemoval.run F hC hδ hgap []) = 0 := ⟨rfl, rfl⟩

omit [∀ i, Fintype (X i)] [∀ i, Finite (X i)] in
theorem pending_within_horizon (F : BudgetRemoval.Family s D C) (hδ : 0 < δ)
    (a : BudgetRemoval.Active F δ) : a.fed.length + 1 ≤ BudgetRemoval.horizon C δ a.budget := by
  have h := BudgetRemoval.active_length F hδ a
  omega

end Closure

section ArbitraryClosure
open scoped BigOperators
variable [∀ i, MetricSpace (X i)]

/-- The final factor is explicit, while the coordinate spaces are arbitrary.
Both paths have the same start and exactly the original named coordinates. -/
theorem self_contained_arbitrary_literal (hk : 0 < k) (hD : 0 < D) (s : Config X) :
    ∃ a : List (Request X D) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ p ∈ r.options, a (hist ++ [r]) p.1 = p.2) ∧
      ∀ (σ : List (Request X D)) (p : Fin (σ.length + 1) → Config X),
        p 0 = s → (∀ t : Fin σ.length, ∃ q ∈ (σ.get t).options, p t.succ q.1 = q.2) →
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (BalancedParameters.factor k D : ℝ) * (∑ t : Fin σ.length, ∑ i, dist (p t.castSucc i) (p t.succ i)) := by
  obtain ⟨A, _, hA⟩ := self_contained_arbitrary hk hD s
  exact (instanceTarget_iff_literal s _).mp ⟨A, hA⟩

theorem weighted_arbitrary_literal (hk : 0 < k) (hD : 0 < D)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Request X D) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ p ∈ r.options, a (hist ++ [r]) p.1 = p.2) ∧
      ∀ (σ : List (Request X D)) (p : Fin (σ.length + 1) → Config X),
        p 0 = s → (∀ t : Fin σ.length, ∃ q ∈ (σ.get t).options, p t.succ q.1 = q.2) →
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (BalancedParameters.factor k D : ℝ) * (∑ t : Fin σ.length, ∑ i, w i * dist (p t.castSucc i) (p t.succ i)) := by
  obtain ⟨A, _, hA⟩ := @self_contained_arbitrary k D hk hD X (weightedMetrics w hw) s
  exact (@instanceTarget_iff_literal k D X (weightedMetrics w hw) s _).mp ⟨A, hA⟩

theorem arbitrary_zero_optimum (hk : 0 < k) (hD : 0 < D) (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A (BalancedParameters.factor k D) ∧
      ∀ σ, optCost s σ = 0 → algCost A σ = 0 := by
  obtain ⟨A, hlazy, hA⟩ := self_contained_arbitrary hk hD s
  exact ⟨A, hlazy, hA, fun _ hσ => strictCompetitive_zero_optimum (by positivity) hA hσ⟩

theorem unrestricted_lazy_optimum (s : Config X) (σ : List (Request X D)) :
    ∃ P : Trace σ, IsLazyPath s P.path σ ∧ optCost s σ = P.cost s :=
  FiniteRestriction.lazy_optimum_attained s σ

end ArbitraryClosure

/-- A concrete unbounded, uncountable instance rules out an accidental finite
coordinate-space hypothesis in the arbitrary-space endpoint. -/
theorem real_line_upper_bound {k : ℕ} (hk : 0 < k) :
    ∃ A : OnlineAlg (X := fun _ : Fin k => ℝ) (fun _ => 0) k,
      IsLazy A ∧ StrictCompetitive A (BalancedParameters.fsc k) := fsc_arbitrary hk (fun _ => 0)

end GeneralizedKServer.UpperBound.Audit

#print axioms GeneralizedKServer.UpperBound.self_contained_finite
#print axioms GeneralizedKServer.UpperBound.self_contained_arbitrary
#print axioms GeneralizedKServer.UpperBound.baseline_arbitrary
#print axioms GeneralizedKServer.UpperBound.fsc_standard_weighted
#print axioms GeneralizedKServer.UpperBound.BalancedParameters.selector_budget
#print axioms GeneralizedKServer.UpperBound.BalancedParameters.fsc_formula
#print axioms GeneralizedKServer.UpperBound.Restricted.optimum_eq_of_supported
#print axioms GeneralizedKServer.UpperBound.FiniteRestriction.lazy_optimum_attained
#print axioms GeneralizedKServer.UpperBound.FiniteActionCompactness.exists_assignment
#print axioms GeneralizedKServer.UpperBound.Audit.self_contained_arbitrary_literal
#print axioms GeneralizedKServer.UpperBound.Audit.weighted_arbitrary_literal
#print axioms GeneralizedKServer.UpperBound.Audit.arbitrary_zero_optimum
#print axioms GeneralizedKServer.UpperBound.Audit.real_line_upper_bound

/-! The final self-contained arbitrary-space theorem must actually use the
balanced construction, both transfer passes, strict closure, exact restriction
of the original benchmark, and compactness of finite actions. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, state) ← liftCoreM <| (ProjectAudit.collect ``GeneralizedKServer.UpperBound.self_contained_arbitrary).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.BalancedProduct.exists_maximizer,
    ``GeneralizedKServer.UpperBound.BalancedProduct.maximizer_full,
    ``GeneralizedKServer.UpperBound.BalancedProduct.maximizer_balanced,
    ``GeneralizedKServer.UpperBound.BalancedProduct.balanced_value,
    ``GeneralizedKServer.UpperBound.BalancedProduct.product_le,
    ``GeneralizedKServer.UpperBound.BalancedParameters.category,
    ``GeneralizedKServer.UpperBound.BalancedParameters.selector_budget,
    ``GeneralizedKServer.UpperBound.BalancedParameters.selector_small,
    ``GeneralizedKServer.UpperBound.BalancedParameters.tracker_exponent,
    ``GeneralizedKServer.UpperBound.BalancedParameters.pool_size,
    ``GeneralizedKServer.UpperBound.BalancedParameters.parameters_factor,
    ``GeneralizedKServer.UpperBound.Moments.exists_selector,
    ``GeneralizedKServer.UpperBound.MovingConverter.position_causal,
    ``GeneralizedKServer.UpperBound.MovingConverter.position_service,
    ``GeneralizedKServer.UpperBound.MovingConverter.hiddenAux_posterior,
    ``GeneralizedKServer.UpperBound.MovingConverter.bayesian_movement,
    ``GeneralizedKServer.UpperBound.MovingConverter.deterministic_movement,
    ``GeneralizedKServer.UpperBound.ParameterizedTransfer.bayesian_online_cost,
    ``GeneralizedKServer.UpperBound.ParameterizedTransfer.deterministic_online_cost,
    ``GeneralizedKServer.UpperBound.ParameterizedClosure.prior_policy,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.exists_law,
    ``GeneralizedKServer.UpperBound.PolicyMixture.exists_prefix_of_prior,
    ``GeneralizedKServer.UpperBound.ParameterizedClosure.replay_cost,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.remove_horizon,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.restartBudget_certificate,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.run_cost,
    ``GeneralizedKServer.UpperBound.SelectionParameters.six_C_H,
    ``GeneralizedKServer.UpperBound.self_contained_finite,
    ``GeneralizedKServer.UpperBound.FiniteRestriction.finite_space,
    ``GeneralizedKServer.UpperBound.FiniteRestriction.word_supported,
    ``GeneralizedKServer.UpperBound.Restricted.optimum_eq,
    ``GeneralizedKServer.UpperBound.Restricted.restrict_comparison,
    ``GeneralizedKServer.UpperBound.Restricted.lazyPath_supported,
    ``GeneralizedKServer.UpperBound.offline_lazification,
    ``GeneralizedKServer.UpperBound.Restricted.extend_cost,
    ``GeneralizedKServer.UpperBound.lazify_cost_le,
    ``GeneralizedKServer.UpperBound.ActionPolicy.option_surjective,
    ``GeneralizedKServer.UpperBound.ActionPolicy.position_encode,
    ``GeneralizedKServer.UpperBound.ActionPolicy.position_congr,
    ``GeneralizedKServer.UpperBound.ActionPolicy.cost_congr,
    ``GeneralizedKServer.UpperBound.ActionPolicy.algorithm_lazy,
    ``GeneralizedKServer.UpperBound.ArbitraryMetrics.finite_family,
    ``GeneralizedKServer.UpperBound.ArbitraryMetrics.finite_assignments,
    ``GeneralizedKServer.UpperBound.FiniteActionCompactness.exists_assignment,
    ``CompactSpace.iInter_nonempty,
    ``isCompact_univ_pi]
  let missing := required.filter fun name => !state.visited.contains name
  unless missing.isEmpty do
    throwError "Self-contained arbitrary-space construction dependencies missing: {missing}"
  logInfo m!"Self-contained arbitrary-space construction audit passed: {required.size} required ingredients."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, state) ← liftCoreM <| (ProjectAudit.collect ``GeneralizedKServer.UpperBound.fsc_standard_weighted).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.self_contained_arbitrary,
    ``GeneralizedKServer.UpperBound.scaledMetric,
    ``GeneralizedKServer.UpperBound.scaled_algCost,
    ``GeneralizedKServer.UpperBound.scaled_traceCost,
    ``GeneralizedKServer.UpperBound.StandardRequests.legal,
    ``GeneralizedKServer.UpperBound.StandardRequests.lazy,
    ``GeneralizedKServer.UpperBound.StandardRequests.weighted_cost]
  let missing := required.filter fun name => !state.visited.contains name
  unless missing.isEmpty do
    throwError "Weighted standard-request construction dependencies missing: {missing}"
  logInfo m!"Weighted standard-request construction audit passed: {required.size} required ingredients."

#print axioms GeneralizedKServer.UpperBound.baseline_finite
#print axioms GeneralizedKServer.UpperBound.baseline_finite_lazy
#print axioms GeneralizedKServer.UpperBound.ultrametric_finite
#print axioms GeneralizedKServer.UpperBound.DeterministicReplay.horizon_competitive
#print axioms GeneralizedKServer.UpperBound.BudgetRemoval.remove_horizon
#print axioms GeneralizedKServer.UpperBound.FiniteMinimax.exists_law
#print axioms GeneralizedKServer.UpperBound.Audit.baseline_literal
#print axioms GeneralizedKServer.UpperBound.Audit.baseline_zero_optimum

/-! The unconditional baseline theorem must contain the actual two passes,
the minimax proof, deterministic replay, and the full charged restart policy. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.baseline_finite
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.MovingConverter.position_initial,
    ``GeneralizedKServer.UpperBound.MovingConverter.position_service,
    ``GeneralizedKServer.UpperBound.MovingConverter.position_causal,
    ``GeneralizedKServer.UpperBound.MovingConverter.hiddenAux_posterior,
    ``GeneralizedKServer.UpperBound.MovingConverter.hiddenAux_movement,
    ``GeneralizedKServer.UpperBound.MovingConverter.expected_poolCost,
    ``GeneralizedKServer.UpperBound.MovingConverter.bayesian_movement,
    ``GeneralizedKServer.UpperBound.MovingConverter.deterministic_movement,
    ``GeneralizedKServer.UpperBound.Moments.bayesian_movement,
    ``GeneralizedKServer.UpperBound.Moments.deterministic_movement,
    ``GeneralizedKServer.UpperBound.Moments.exists_selector,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.finalPool_movement,
    ``GeneralizedKServer.UpperBound.QuantizedPools.encode_step,
    ``GeneralizedKServer.UpperBound.TransferGeometry.decode_movement,
    ``GeneralizedKServer.UpperBound.CodedProcess.movement,
    ``GeneralizedKServer.UpperBound.TransferConstants.physical_bound,
    ``GeneralizedKServer.UpperBound.BaselineTransfer.bayesian_online_cost,
    ``GeneralizedKServer.UpperBound.BaselineTransfer.deterministic_online_cost,
    ``GeneralizedKServer.UpperBound.LegalSupply.service,
    ``GeneralizedKServer.UpperBound.HistoryObservation.supply_prefix,
    ``GeneralizedKServer.UpperBound.CanonicalOffline.prior_policy,
    ``GeneralizedKServer.UpperBound.optCost_attained,
    ``GeneralizedKServer.UpperBound.optCost_padLast,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.positive_square_step,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.exists_law,
    ``GeneralizedKServer.UpperBound.PolicyMixture.exists_prefix_of_prior,
    ``GeneralizedKServer.UpperBound.PolicyMixture.law_bound,
    ``GeneralizedKServer.UpperBound.DeterministicReplay.supply,
    ``GeneralizedKServer.UpperBound.DeterministicReplay.horizon_competitive,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.exists_gap,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.first_miss_opt_pos,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.horizon_gap,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.active_length,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.Family.abort,
    ``GeneralizedKServer.UpperBound.optCost_sublist,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.fresh_exists,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.restartBudget_certificate,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.return_cost,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.firstMiss,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.accept,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.restartEmpty,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.restartFresh,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.stepResult,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.run_cost,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.run_invariant,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.invariant_bound,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.remove_horizon,
    ``GeneralizedKServer.UpperBound.Constants.six_C_H]
  let missing := required.filter fun name => !state.visited.contains name
  unless missing.isEmpty do
    throwError "Baseline competitive theorem construction dependencies missing: {missing}"
  logInfo m!"Baseline competitive theorem construction audit passed: {required.size} required ingredients."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, state) ← liftCoreM <| (ProjectAudit.collect ``GeneralizedKServer.UpperBound.ultrametric_finite).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.UltrametricClosure.prior_policy,
    ``GeneralizedKServer.UpperBound.baseline_C_U,
    ``GeneralizedKServer.UpperBound.baseline_online_C_R,
    ``GeneralizedKServer.UpperBound.FiniteLaw.map_transport_le,
    ``GeneralizedKServer.UpperBound.FiniteMinimax.exists_law,
    ``GeneralizedKServer.UpperBound.UltrametricClosure.replay_cost,
    ``GeneralizedKServer.UpperBound.BudgetRemoval.remove_horizon,
    ``GeneralizedKServer.UpperBound.Constants.six_C_R_C_U]
  for name in required do
    unless state.visited.contains name do
      throwError "Ultrametric competitive theorem construction dependency missing: {name}"
  logInfo m!"Ultrametric competitive theorem construction audit passed: {required.size} required ingredients."

#print axioms GeneralizedKServer.UpperBound.instanceTarget_iff_literal
#print axioms GeneralizedKServer.UpperBound.instanceTarget_iff_optCost
#print axioms GeneralizedKServer.UpperBound.instanceTarget_iff_lazy
#print axioms GeneralizedKServer.UpperBound.horizon_strictCompetitive_iff_optCost
#print axioms GeneralizedKServer.UpperBound.onlineTrace_cost
#print axioms GeneralizedKServer.UpperBound.Trace.cost_eq_sum
#print axioms GeneralizedKServer.UpperBound.optCost_attained
#print axioms GeneralizedKServer.UpperBound.optCost_sublist
#print axioms GeneralizedKServer.UpperBound.optCost_padLast
#print axioms GeneralizedKServer.UpperBound.strictCompetitive_zero_optimum
#print axioms GeneralizedKServer.UpperBound.lazify_cost_le
#print axioms GeneralizedKServer.UpperBound.offline_lazification
#print axioms GeneralizedKServer.UpperBound.CausalRule.run_eq_of_prefix_eq
#print axioms GeneralizedKServer.UpperBound.tupleCross_card
#print axioms GeneralizedKServer.UpperBound.serves_tupleCross
#print axioms GeneralizedKServer.UpperBound.scaledMetric
#print axioms GeneralizedKServer.UpperBound.scaled_traceCost
#print axioms GeneralizedKServer.UpperBound.scaled_algCost
#print axioms GeneralizedKServer.UpperBound.Constants.B_recurrence
#print axioms GeneralizedKServer.UpperBound.Constants.B_add
#print axioms GeneralizedKServer.UpperBound.Constants.H_eq_prod
#print axioms GeneralizedKServer.UpperBound.Constants.C_eq_sum
#print axioms GeneralizedKServer.UpperBound.Constants.Q_eq_prod
#print axioms GeneralizedKServer.UpperBound.Constants.six_C_H
#print axioms GeneralizedKServer.UpperBound.FiniteLaw.mass_mul_conditionWith
#print axioms GeneralizedKServer.UpperBound.FiniteLaw.bind_fiber
#print axioms GeneralizedKServer.UpperBound.FiniteLaw.pi_marginal
#print axioms GeneralizedKServer.UpperBound.Coupling.exists_min_cost
#print axioms GeneralizedKServer.UpperBound.transportCost_attained
#print axioms GeneralizedKServer.UpperBound.transportCost_map_le
#print axioms GeneralizedKServer.UpperBound.W1_triangle
#print axioms GeneralizedKServer.UpperBound.Coupling.exists_gluing
#print axioms GeneralizedKServer.UpperBound.OrderedTree.exists_joint
#print axioms GeneralizedKServer.UpperBound.exists_optimal_path_law
#print axioms GeneralizedKServer.UpperBound.Coupling.maximal_mismatch
#print axioms GeneralizedKServer.UpperBound.Coupling.liftCategories_projects
#print axioms GeneralizedKServer.UpperBound.FiniteLaw.tower_weighted
#print axioms GeneralizedKServer.UpperBound.FiniteLaw.expected_predictive_transport_le
#print axioms GeneralizedKServer.UpperBound.applyCoordinateKernels_prob
#print axioms GeneralizedKServer.UpperBound.applyCoordinateKernels_marginal
#print axioms GeneralizedKServer.UpperBound.Audit.correlated_law_is_not_product
#print axioms GeneralizedKServer.UpperBound.Audit.predictive_is_not_revealed_posterior
#print axioms GeneralizedKServer.UpperBound.Flat.carrier_subset_union_iff
#print axioms GeneralizedKServer.UpperBound.Flat.canonical_unique
#print axioms GeneralizedKServer.UpperBound.Components.exists_last_difference
#print axioms GeneralizedKServer.UpperBound.Components.count_le_of_above_eq
#print axioms GeneralizedKServer.UpperBound.Flat.inter_count_le
#print axioms GeneralizedKServer.UpperBound.Generated.count_le
#print axioms GeneralizedKServer.UpperBound.Generated.rank_lt
#print axioms GeneralizedKServer.UpperBound.Realizes.split_iff
#print axioms GeneralizedKServer.UpperBound.exists_relation_witness
#print axioms GeneralizedKServer.UpperBound.NearestAnchor.exists_extension
#print axioms GeneralizedKServer.UpperBound.ultrametric_selection_finiteness
#print axioms GeneralizedKServer.UpperBound.ultrametric_selection_of_small_subfamilies
#print axioms GeneralizedKServer.UpperBound.Audit.finiteness_literal
#print axioms GeneralizedKServer.UpperBound.Audit.empty_cross_infeasible
#print axioms GeneralizedKServer.UpperBound.Audit.zero_distance_conflicting_pins

#print axioms GeneralizedKServer.UpperBound.Moments.feature_movement
#print axioms GeneralizedKServer.UpperBound.Moments.energy_transport
#print axioms GeneralizedKServer.UpperBound.Moments.energy_dirac
#print axioms GeneralizedKServer.UpperBound.Moments.exists_selector
#print axioms GeneralizedKServer.UpperBound.Features.posterior_change_potential
#print axioms GeneralizedKServer.UpperBound.baseline_C_R
#print axioms GeneralizedKServer.UpperBound.baseline_C_U
#print axioms GeneralizedKServer.UpperBound.baseline_online_C_R
#print axioms GeneralizedKServer.UpperBound.baseline_online_C_U
#print axioms GeneralizedKServer.UpperBound.Audit.selector_literal
#print axioms GeneralizedKServer.UpperBound.Audit.baseline_rule_position
#print axioms GeneralizedKServer.UpperBound.Audit.deterministic_literal
#print axioms GeneralizedKServer.UpperBound.Audit.bayesian_literal
#print axioms GeneralizedKServer.UpperBound.Audit.stationary_hidden_cost_zero

#print axioms GeneralizedKServer.UpperBound.IntervalPolynomial.ordered_cap_max_envelope
#print axioms GeneralizedKServer.UpperBound.TrackerWeights.B_lt_M
#print axioms GeneralizedKServer.UpperBound.PosteriorTracker.paying_replacement
#print axioms GeneralizedKServer.UpperBound.PosteriorTracker.repair_spec
#print axioms GeneralizedKServer.UpperBound.PosteriorTracker.pools_causal
#print axioms GeneralizedKServer.UpperBound.PosteriorTracker.prefix_zero_cost
#print axioms GeneralizedKServer.UpperBound.posterior_tracker_cost
#print axioms GeneralizedKServer.UpperBound.posterior_tracker_service
#print axioms GeneralizedKServer.UpperBound.TrackerWeights.baseline_pool_size
#print axioms GeneralizedKServer.UpperBound.Audit.tracker_duplicate_names
#print axioms GeneralizedKServer.UpperBound.Audit.tracker_round_trip_charged

#print axioms GeneralizedKServer.UpperBound.PoolKernel.law_rational
#print axioms GeneralizedKServer.UpperBound.PoolKernel.moving_retraction
#print axioms GeneralizedKServer.UpperBound.MovingPools.extendedLaw_certificate
#print axioms GeneralizedKServer.UpperBound.MovingPools.codedRequest
#print axioms GeneralizedKServer.UpperBound.MovingPools.serves_decode
#print axioms GeneralizedKServer.UpperBound.CodedProcess.verified
#print axioms GeneralizedKServer.UpperBound.fixed_pool_geometry
#print axioms GeneralizedKServer.UpperBound.PosteriorTracker.finalPool_movement
#print axioms GeneralizedKServer.UpperBound.QuantizedPools.encode_causal
#print axioms GeneralizedKServer.UpperBound.QuantizedPools.decode_causal
#print axioms GeneralizedKServer.UpperBound.Audit.represented_point_round_trip
#print axioms GeneralizedKServer.UpperBound.Audit.quantizer_return_to_zero

/-! The one-law certificate must use the actual kernel, optimal path gluing,
full joint posterior, service proof and observation-measurable encoding. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, state) ← liftCoreM <| (ProjectAudit.collect ``GeneralizedKServer.UpperBound.CodedProcess.verified).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.PoolKernel.law,
    ``GeneralizedKServer.UpperBound.PoolKernel.law_support,
    ``GeneralizedKServer.UpperBound.PoolKernel.law_fix,
    ``GeneralizedKServer.UpperBound.PoolKernel.near_transport,
    ``GeneralizedKServer.UpperBound.PoolKernel.far_transport,
    ``GeneralizedKServer.UpperBound.FiniteLaw.normalized_variation,
    ``GeneralizedKServer.UpperBound.Coupling.maximal_named_cost,
    ``GeneralizedKServer.UpperBound.exists_optimal_path_law,
    ``GeneralizedKServer.UpperBound.MovingPools.pathLaw_marginal,
    ``GeneralizedKServer.UpperBound.FiniteLaw.extendKernel_conditional_weighted,
    ``GeneralizedKServer.UpperBound.MovingPools.extendedLaw_posterior,
    ``GeneralizedKServer.UpperBound.MovingPools.projected_service,
    ``GeneralizedKServer.UpperBound.MovingPools.extendedLaw_start,
    ``GeneralizedKServer.UpperBound.MovingPools.extendedLaw_movement,
    ``GeneralizedKServer.UpperBound.MovingPools.extendedLaw_coded_posterior,
    ``GeneralizedKServer.UpperBound.MovingPools.extendedLaw_coded_service,
    ``GeneralizedKServer.UpperBound.ObservedCode.encode_spec,
    ``GeneralizedKServer.UpperBound.QuantizedPools.encode_causal,
    ``GeneralizedKServer.UpperBound.QuantizedPools.encode_step,
    ``GeneralizedKServer.UpperBound.CodedProcess.start,
    ``GeneralizedKServer.UpperBound.CodedProcess.movement]
  for name in required do
    unless state.visited.contains name do
      throwError "Moving-pool process construction dependency missing: {name}"
  logInfo m!"Moving-pool process construction audit passed: {required.size} required ingredients."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, state) ← liftCoreM <| (ProjectAudit.collect ``GeneralizedKServer.UpperBound.fixed_pool_geometry).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.DistanceQuantizer.step_credit,
    ``GeneralizedKServer.UpperBound.DistanceQuantizer.variation_bound,
    ``GeneralizedKServer.UpperBound.DistanceQuantizer.dyadic_gap,
    ``GeneralizedKServer.UpperBound.SingleLinkage.height_toPath_le,
    ``GeneralizedKServer.UpperBound.SingleLinkage.physical_bound,
    ``GeneralizedKServer.UpperBound.SingleLinkage.strict_threshold,
    ``GeneralizedKServer.UpperBound.SingleLinkage.linkage_agreement,
    ``GeneralizedKServer.UpperBound.NameCode.separator_of_leaders,
    ``GeneralizedKServer.UpperBound.NameCode.isometry,
    ``GeneralizedKServer.UpperBound.NameCode.radius_high_eq,
    ``GeneralizedKServer.UpperBound.NameCode.stability,
    ``GeneralizedKServer.UpperBound.QuantizedPools.hierarchy_mem_catalogue,
    ``GeneralizedKServer.UpperBound.QuantizedPools.code,
    ``GeneralizedKServer.UpperBound.QuantizedPools.pair_charge,
    ``GeneralizedKServer.UpperBound.QuantizedPools.total_change_budget,
    ``GeneralizedKServer.UpperBound.OrderedDecoder.argmin,
    ``GeneralizedKServer.UpperBound.OrderedDecoder.nonexpansive,
    ``GeneralizedKServer.UpperBound.OrderedDecoder.temporal,
    ``GeneralizedKServer.UpperBound.OrderedDecoder.physical_bound]
  for name in required do
    unless state.visited.contains name do
      throwError "Fixed pool geometry construction dependency missing: {name}"
  logInfo m!"Fixed pool geometry construction audit passed: {required.size} required ingredients."

/-! The tracker endpoint must use the proved interval inequality, constants,
replacement construction, terminating loop and hidden-state telescoping. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.posterior_tracker_cost
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.exists_breakpoints,
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.rankIntegral_eq_grid,
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.segment_ratios,
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.segment_expect,
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.vertex_le_convolution,
    ``GeneralizedKServer.UpperBound.IntervalPolynomial.reciprocal_rank_envelope,
    ``GeneralizedKServer.UpperBound.TrackerWeights.convolution_le_four,
    ``GeneralizedKServer.UpperBound.TrackerWeights.sum_by_blocks,
    ``GeneralizedKServer.UpperBound.TrackerWeights.L_lower,
    ``GeneralizedKServer.UpperBound.TrackerWeights.denominator_gt_four,
    ``GeneralizedKServer.UpperBound.TrackerWeights.B_lt_M,
    ``GeneralizedKServer.UpperBound.OrderedPotential.potential_lipschitz,
    ``GeneralizedKServer.UpperBound.OrderedPotential.value_update_integral,
    ``GeneralizedKServer.UpperBound.OrderedPotential.value_insert_zero,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.paying_replacement,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.chooseMove,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.goodMove_rank,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.repair_spec,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.paidTrace_bound,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.pools_adapted,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.observed_expect,
    ``GeneralizedKServer.UpperBound.PosteriorTracker.prefix_potential]
  for name in required do
    unless state.visited.contains name do
      throwError "Posterior tracker construction dependency missing: {name}"
  logInfo m!"Posterior tracker construction audit passed: {required.size} required ingredients."

/-! Checkpoint 4 endpoints must use the actual selector, probability construction,
reference recursion and hidden-movement proof, rather than uninstantiated contracts. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.baseline_online_C_U
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.DyadicScales.exists_scales,
    ``GeneralizedKServer.UpperBound.DyadicScales.sum_below_le,
    ``GeneralizedKServer.UpperBound.Moments.feature_movement,
    ``GeneralizedKServer.UpperBound.PartialMoments.nonempty_indicator_movement,
    ``GeneralizedKServer.UpperBound.Moments.exists_selector,
    ``GeneralizedKServer.UpperBound.CategoryBound.baseline,
    ``GeneralizedKServer.UpperBound.Moments.anchors_total,
    ``GeneralizedKServer.UpperBound.Moments.exists_edge,
    ``GeneralizedKServer.UpperBound.Moments.radius_cut,
    ``GeneralizedKServer.UpperBound.CategoryMoments.totalVariation_le,
    ``GeneralizedKServer.UpperBound.Coupling.maximal_mismatch,
    ``GeneralizedKServer.UpperBound.Coupling.exists_category_lift,
    ``GeneralizedKServer.UpperBound.SelectorGluing.exists_good_law,
    ``GeneralizedKServer.UpperBound.SelectorGluing.extend_success,
    ``GeneralizedKServer.UpperBound.ultrametric_selection_of_small_subfamilies,
    ``GeneralizedKServer.UpperBound.NearestAnchor.extend_labels,
    ``GeneralizedKServer.UpperBound.Reference.nearest_close,
    ``GeneralizedKServer.UpperBound.Reference.square_drop,
    ``GeneralizedKServer.UpperBound.Features.states_adapted,
    ``GeneralizedKServer.UpperBound.Features.posterior_change_potential,
    ``GeneralizedKServer.UpperBound.FiniteLaw.observed_reference_drop,
    ``GeneralizedKServer.UpperBound.Moments.converter_run,
    ``GeneralizedKServer.UpperBound.Moments.bayesian_movement]
  for name in required do
    unless state.visited.contains name do
      throwError "Bayesian converter construction dependency missing: {name}"
  logInfo m!"Bayesian converter construction audit passed: {required.size} required ingredients."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.baseline_online_C_R
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.Moments.exists_selector,
    ``GeneralizedKServer.UpperBound.Moments.converter_run,
    ``GeneralizedKServer.UpperBound.Moments.deterministic_movement,
    ``GeneralizedKServer.UpperBound.Moments.moment_transport,
    ``GeneralizedKServer.UpperBound.Coupling.exists_min_cost,
    ``GeneralizedKServer.UpperBound.Features.changes_variation,
    ``GeneralizedKServer.UpperBound.Reference.count_variation,
    ``GeneralizedKServer.UpperBound.Reference.absolute_drop,
    ``GeneralizedKServer.UpperBound.Reference.nearest_close]
  for name in required do
    unless state.visited.contains name do
      throwError "Deterministic converter construction dependency missing: {name}"
  logInfo m!"Deterministic converter construction audit passed: {required.size} required ingredients."

/-! The finiteness endpoint must actually use the profile induction, exact
hierarchy semantics, witness construction and extension to original locations. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.ultrametric_selection_finiteness
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.finite_source_infeasible_witness,
    ``GeneralizedKServer.UpperBound.exists_relation_witness,
    ``GeneralizedKServer.UpperBound.Generated.bounded_tail,
    ``GeneralizedKServer.UpperBound.RankDerivation.bound,
    ``GeneralizedKServer.UpperBound.Components.exists_last_difference,
    ``GeneralizedKServer.UpperBound.Flat.inter_count_le,
    ``GeneralizedKServer.UpperBound.Flat.inter_count_le_of_above_eq_left,
    ``GeneralizedKServer.UpperBound.Flat.image_carrier,
    ``GeneralizedKServer.UpperBound.Hierarchy.exists_split,
    ``GeneralizedKServer.UpperBound.Realizes.split_iff,
    ``GeneralizedKServer.UpperBound.Realizes.project_iff,
    ``GeneralizedKServer.UpperBound.Balls.project_surjective,
    ``GeneralizedKServer.UpperBound.witnessBudget_branch,
    ``GeneralizedKServer.UpperBound.NearestAnchor.exists_extension,
    ``GeneralizedKServer.UpperBound.NearestAnchor.nearest_nonexpansive]
  for name in required do
    unless state.visited.contains name do
      throwError "Finiteness construction dependency missing: {name}"
  logInfo m!"Finiteness construction audit passed: {required.size} required ingredients."

/-! The optimal path theorem must use the concrete minimization and gluing proofs. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let endpoint := ``GeneralizedKServer.UpperBound.exists_optimal_path_law
  let (_, state) ← liftCoreM <| (ProjectAudit.collect endpoint).run {}
  let required : Array Name := #[
    ``GeneralizedKServer.UpperBound.Coupling.exists_min_cost,
    ``GeneralizedKServer.UpperBound.OrderedTree.exists_joint,
    ``GeneralizedKServer.UpperBound.Coupling.extend_pair,
    ``GeneralizedKServer.UpperBound.Coupling.kernel_mass,
    ``GeneralizedKServer.UpperBound.FiniteLaw.mass_mul_conditionWith]
  for name in required do
    unless state.visited.contains name do
      throwError "Optimal path construction dependency missing: {name}"
  logInfo m!"Optimal path construction audit passed: {required.size} required ingredients."

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if Name.isPrefixOf `GeneralizedKServer.UpperBound (privateToUserName name)
    then some name else none
  unless !roots.isEmpty do
    throwError "No upper-bound declarations found."
  let (_, state) ← liftCoreM <| (roots.forM ProjectAudit.collect).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Upper-bound axiom audit failed: {forbidden}"
  logInfo m!"Upper-bound axiom audit passed: {roots.length} declarations; axioms {state.axioms}."

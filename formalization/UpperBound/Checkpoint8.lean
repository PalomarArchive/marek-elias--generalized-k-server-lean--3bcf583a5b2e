module

public import UpperBound.ParameterizedClosure
public import UpperBound.BalancedParameters
public import UpperBound.Compactness
public import UpperBound.Checkpoint7

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Checkpoint 8: self-contained improved factors and arbitrary metric spaces

All geometric, probabilistic, balancing, restriction, and compactness obligations
are discharged. The policy has the original named servers and prescribed start,
no horizon input, and no additive term. No classical-server theorem is assumed.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound
universe u

theorem self_contained_finite {k D : ℕ} (hk : 0 < k) (hD : 0 < D) :
    FiniteMetricTarget.{u} k D (BalancedParameters.factor k D) := by
  have h := parameterized_finite.{u} (BalancedParameters.parameters hk D) hk hD
  rwa [BalancedParameters.parameters_factor] at h

theorem self_contained_finite_lazy {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A (BalancedParameters.factor k D) :=
  (instanceTarget_iff_lazy s _).mp (self_contained_finite hk hD X s)

theorem baseline_arbitrary {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A (Constants.factor k D) :=
  finite_to_arbitrary hD _ (by positivity) (baseline_finite k D hk hD) s

theorem self_contained_arbitrary {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A (BalancedParameters.factor k D) :=
  finite_to_arbitrary hD _ (by positivity) (self_contained_finite hk hD) s

/-- The standard D=k factor from Section 11, valid on arbitrary coordinate metrics. -/
theorem fsc_arbitrary {k : ℕ} (hk : 0 < k)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ StrictCompetitive A (BalancedParameters.fsc k) :=
  self_contained_arbitrary hk hk s

end GeneralizedKServer.UpperBound

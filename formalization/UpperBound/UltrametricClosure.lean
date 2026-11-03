module

public import UpperBound.UltrametricConversion
public import UpperBound.BudgetRemoval

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Strict finite-ultrametric competitiveness without representative transfer -/

noncomputable section
namespace GeneralizedKServer.UpperBound
universe u

namespace Constants
def ultrametricFactor (k D : ℕ) : ℕ := 1024 * k ^ 2 * 4 ^ k * m k D ^ 3

theorem six_C_R_C_U (k D : ℕ) : 6 * (C_R k D * C_U k D) = (ultrametricFactor k D : ℝ) := by
  unfold C_R C_U ultrametricFactor
  push_cast
  have hp : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using! mul_pow (2 : ℝ) 2 k
  rw [pow_add, hp]
  ring
end Constants

namespace UltrametricClosure
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

def law (hD : 0 < D) (s : Config X) (N : ℕ) : FiniteLaw (HorizonAlg s D N) :=
  (PolicyMixture.exists_prefix_of_prior s N (Constants.C_U k D) (prior_policy hD s N)).choose

theorem law_bound (hD : 0 < D) (s : Config X) (N : ℕ) (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (law hD s N).expect (fun A => algCost A.extend hist) ≤ Constants.C_U k D * optCost s hist :=
  (PolicyMixture.exists_prefix_of_prior s N (Constants.C_U k D) (prior_policy hD s N)).choose_spec hist hlen

def horizon (hD : 0 < D) (s : Config X) (N : ℕ) : HorizonAlg s D N :=
  (replay hD s (law hD s N)).restrict N

theorem horizon_bound (hD : 0 < D) (s : Config X) (N : ℕ) (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (horizon hD s N).cost hist hlen ≤ (Constants.C_R k D * Constants.C_U k D) * optCost s hist := by
  rw [horizon, OnlineAlg.restrict_cost]
  exact (replay_cost hD s _ hist).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (law_bound hD s N hist hlen) (by unfold Constants.C_R; positivity))

theorem horizon_competitive (hD : 0 < D) (s : Config X) (N : ℕ) :
    (horizon hD s N).StrictCompetitive (Constants.C_R k D * Constants.C_U k D) :=
  (horizon_strictCompetitive_iff_optCost _ _ (by unfold Constants.C_R Constants.C_U; positivity)).mpr
    (horizon_bound hD s N)

end UltrametricClosure

/-- Corollary 9.3: no representative-transfer factors are needed on ultrametrics. -/
theorem ultrametric_finite {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
    [∀ i, Finite (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, StrictCompetitive A (Constants.ultrametricFactor k D) := by
  letI (i : Fin k) : Fintype (X i) := Fintype.ofFinite (X i)
  have h := BudgetRemoval.remove_horizon s
    (one_le_mul_of_one_le_of_one_le (Constants.one_le_C_R hk D) (Constants.one_le_C_U hk D))
    (fun N => ⟨UltrametricClosure.horizon hD s N, UltrametricClosure.horizon_competitive hD s N⟩)
  rwa [Constants.six_C_R_C_U] at h

end GeneralizedKServer.UpperBound

module

public import UpperBound.PolicyMixture

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Deterministic replay computes laws of the fixed policy mixture -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace DeterministicReplay
universe u
variable {k D N : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

def supply (s : Config X) (P : FiniteLaw (HorizonAlg s D N)) (hist : List (Request X D)) : JointLaw X :=
  P.map (fun A => A.extend.pos hist)

omit [∀ i, MetricSpace (X i)] in
theorem service (s : Config X) (P : FiniteLaw (HorizonAlg s D N)) (hist : List (Request X D)) (r : Request X D) :
    servingMass (supply s P (hist ++ [r])) r = 1 := by
  change (P.map _).mass _ = 1
  rw [FiniteLaw.mass_map]
  exact P.mass_one_of_support _ (fun A _ => A.extend.legal hist r)

def algorithm (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N)) : OnlineAlg s D :=
  BaselineTransfer.online hD s (supply s P) (service s P)

theorem cost (hk : 0 < k) (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N))
    (hist : List (Request X D)) :
    algCost (algorithm hD s P) hist ≤ Constants.C_L k D * P.expect (fun A => algCost A.extend hist) :=
  BaselineTransfer.deterministic_online_cost hk hD s (supply s P) (service s P) P
    (fun n A => A.extend.pos (hist.take n)) (fun A => A.extend.initial) hist (fun _ _ => rfl)

def horizon (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) : HorizonAlg s D N :=
  (algorithm hD s (PolicyMixture.law hk hD s N)).restrict N

theorem horizon_bound (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (horizon hk hD s N).cost hist hlen ≤ Constants.C_H k D * optCost s hist := by
  rw [horizon, OnlineAlg.restrict_cost]
  have hC : 0 ≤ Constants.C_L k D := by unfold Constants.C_L Constants.C_R; positivity
  calc
    _ ≤ Constants.C_L k D * (PolicyMixture.law hk hD s N).expect (fun A => algCost A.extend hist) := cost hk hD s _ hist
    _ ≤ Constants.C_L k D * (Constants.C_B k D * optCost s hist) :=
      mul_le_mul_of_nonneg_left (PolicyMixture.law_bound hk hD s N hist hlen) hC
    _ = _ := by rw [← mul_assoc, Constants.C_L_mul_C_B]

theorem horizon_competitive (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) :
    (horizon hk hD s N).StrictCompetitive (Constants.C_H k D) := by
  intro hist hlen tr
  exact (horizon_bound hk hD s N hist hlen).trans (mul_le_mul_of_nonneg_left (optCost_le_trace s tr)
    (by unfold Constants.C_H Constants.C_U Constants.C_R; positivity))

end DeterministicReplay
end GeneralizedKServer.UpperBound

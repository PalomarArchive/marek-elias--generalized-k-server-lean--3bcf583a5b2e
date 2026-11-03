module

public import UpperBound.ParameterizedTransfer
public import UpperBound.DeterministicReplay
public import UpperBound.BudgetRemoval

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite minimax, replay, and strict closure for any proved parameter choice -/

noncomputable section
namespace GeneralizedKServer.UpperBound.ParameterizedClosure
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable (params : SelectionParameters k D)

theorem prior_policy (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (P : FiniteLaw (CanonicalOffline.Word X D N)) : ∃ A : HorizonAlg s D N,
      P.expect (fun w => A.cost w.val (by rw [w.property])) ≤ params.C_B * P.expect (fun w => optCost s w.val) := by
  let hist : CanonicalOffline.Word X D N → List (Request X D) := fun w => w.val
  have hlen : ∀ w, (hist w).length = N := fun w => w.property
  let supply := HistoryObservation.supply s P hist hlen (CanonicalOffline.path s)
  have hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1 := HistoryObservation.supply_service s P hist hlen _
  let A := ParameterizedTransfer.online params hD s supply hs
  refine ⟨A.restrict N, ?_⟩
  have hb := ParameterizedTransfer.bayesian_online_cost params hk hD s supply hs P
    (HistoryObservation.obs hist hlen) (CanonicalOffline.path s) (HistoryObservation.refines hist hlen)
    (CanonicalOffline.initial s) N hist hlen (fun w hw n hn => HistoryObservation.supply_prefix s P hist hlen _
      (CanonicalOffline.initial s) (fun w _ h r hp => CanonicalOffline.service s w h r hp) w hw n hn)
  simpa only [OnlineAlg.restrict_cost, CanonicalOffline.cost] using! hb

def law (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) : FiniteLaw (HorizonAlg s D N) :=
  (PolicyMixture.exists_prefix_of_prior s N params.C_B (prior_policy params hk hD s N)).choose

theorem law_bound (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (law params hk hD s N).expect (fun A => algCost A.extend hist) ≤ params.C_B * optCost s hist :=
  (PolicyMixture.exists_prefix_of_prior s N params.C_B (prior_policy params hk hD s N)).choose_spec hist hlen

def replay {N : ℕ} (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N)) : OnlineAlg s D :=
  ParameterizedTransfer.online params hD s (DeterministicReplay.supply s P) (DeterministicReplay.service s P)

theorem replay_cost {N : ℕ} (hk : 0 < k) (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N))
    (hist : List (Request X D)) :
    algCost (replay params hD s P) hist ≤ params.C_L * P.expect (fun A => algCost A.extend hist) :=
  ParameterizedTransfer.deterministic_online_cost params hk hD s _ (DeterministicReplay.service s P) P
    (fun n A => A.extend.pos (hist.take n)) (fun A => A.extend.initial) hist (fun _ _ => rfl)

def horizon (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) : HorizonAlg s D N :=
  (replay params hD s (law params hk hD s N)).restrict N

theorem horizon_bound (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (horizon params hk hD s N).cost hist hlen ≤ params.C_H * optCost s hist := by
  rw [horizon, OnlineAlg.restrict_cost]
  have hC : 0 ≤ params.C_L := by unfold SelectionParameters.C_L SelectionParameters.C_R; positivity
  exact (replay_cost params hk hD s _ hist).trans (by
    rw [SelectionParameters.C_H, mul_assoc]
    exact mul_le_mul_of_nonneg_left (law_bound params hk hD s N hist hlen) hC)

theorem horizon_competitive (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) :
    (horizon params hk hD s N).StrictCompetitive params.C_H :=
  (horizon_strictCompetitive_iff_optCost _ _ (le_trans (by norm_num) (params.one_le_C_H hk))).mpr
    (horizon_bound params hk hD s N)

end ParameterizedClosure

theorem parameterized_finite {k D : ℕ} (params : SelectionParameters k D) (hk : 0 < k) (hD : 0 < D) :
    FiniteMetricTarget.{u} k D params.factor := by
  intro X _ _ s
  letI (i : Fin k) : Fintype (X i) := Fintype.ofFinite (X i)
  have h := BudgetRemoval.remove_horizon s (params.one_le_C_H hk)
    (fun N => ⟨ParameterizedClosure.horizon params hk hD s N, ParameterizedClosure.horizon_competitive params hk hD s N⟩)
  rwa [SelectionParameters.six_C_H] at h

end GeneralizedKServer.UpperBound

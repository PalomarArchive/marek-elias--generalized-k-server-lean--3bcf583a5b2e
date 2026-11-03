module

public import UpperBound.DeterministicReplay

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The two direct ultrametric passes, with legal completion off support -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.UltrametricClosure
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

omit [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] in
theorem near_service (supply : List (Request X D) → JointLaw X)
    (hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1) (h : List (Request X D)) (r : Request X D) :
    1 - Moments.baselineEpsilon k D ≤ servingMass (supply (h ++ [r])) r := by
  rw [hs]
  have he : 0 ≤ Moments.baselineEpsilon k D := by unfold Moments.baselineEpsilon; positivity
  linarith

theorem bayesian_cost {Ω O : Type*} [Fintype Ω] [Fintype O]
    (hD : 0 < D) (s : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = s)
    (N : ℕ) (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N)
    (hlaw : ∀ ω, P ω ≠ 0 → ∀ t ≤ N, supply ((hist ω).take t) = Features.posteriors P obs Y ω t) :
    P.expect (fun ω => algCost (baselineOnline hD s supply (near_service supply hs)) (hist ω)) ≤
      Constants.C_U k D * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have he : P.expect (fun ω => algCost (baselineOnline hD s supply (near_service supply hs)) (hist ω)) =
      P.expect (fun ω => TransferGeometry.movement (baselinePosition hD s (Features.posteriors P obs Y ω)) N) := by
    apply P.expect_congr_support
    intro ω hω
    have hp (t : ℕ) (ht : t ≤ N) :
        ((Moments.converter (Moments.baselineSelector DyadicScales.choose hD s) s).run s supply ((hist ω).take t)).2 =
          baselinePosition hD s (Features.posteriors P obs Y ω) t := by
      rw [Moments.converter_prefix _ s supply (hist ω) t (by rw [hlen]; exact ht)]
      unfold baselinePosition Moments.position
      congr 1
      exact Features.states_congr _ _ _ _ _ t (fun n hn => hlaw ω hω n (hn.trans ht))
    unfold algCost historyCost TransferGeometry.movement
    rw [hlen]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    change d1 ((Moments.converter _ s).run s supply ((hist ω).take t)).2
      ((Moments.converter _ s).run s supply ((hist ω).take (t + 1))).2 = _
    rw [hp t (by omega), hp (t + 1) (by omega)]
  rw [he]
  exact baseline_C_U hD s P obs Y href h₀ N

theorem prior_policy (hD : 0 < D) (s : Config X) (N : ℕ)
    (P : FiniteLaw (CanonicalOffline.Word X D N)) : ∃ A : HorizonAlg s D N,
      P.expect (fun w => A.cost w.val (by rw [w.property])) ≤
        Constants.C_U k D * P.expect (fun w => optCost s w.val) := by
  let hist : CanonicalOffline.Word X D N → List (Request X D) := fun w => w.val
  have hlen : ∀ w, (hist w).length = N := fun w => w.property
  let supply := HistoryObservation.supply s P hist hlen (CanonicalOffline.path s)
  have hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1 := HistoryObservation.supply_service s P hist hlen _
  let A := baselineOnline hD s supply (near_service supply hs)
  refine ⟨A.restrict N, ?_⟩
  have hb := bayesian_cost hD s supply hs P (HistoryObservation.obs hist hlen) (CanonicalOffline.path s)
    (HistoryObservation.refines hist hlen) (CanonicalOffline.initial s) N hist hlen
    (fun w hw n hn => HistoryObservation.supply_prefix s P hist hlen (CanonicalOffline.path s)
      (CanonicalOffline.initial s) (fun w _ h r hp => CanonicalOffline.service s w h r hp) w hw n hn)
  simpa only [OnlineAlg.restrict_cost, CanonicalOffline.cost] using! hb

def replay {N : ℕ} (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N)) : OnlineAlg s D :=
  baselineOnline hD s (DeterministicReplay.supply s P) (near_service _ (DeterministicReplay.service s P))

theorem replay_cost {N : ℕ} (hD : 0 < D) (s : Config X) (P : FiniteLaw (HorizonAlg s D N))
    (hist : List (Request X D)) :
    algCost (replay hD s P) hist ≤ Constants.C_R k D * P.expect (fun A => algCost A.extend hist) := by
  have h₀ : DeterministicReplay.supply s P [] = FiniteLaw.pure s := by
    unfold DeterministicReplay.supply
    have he : (fun A : HorizonAlg s D N => A.extend.pos []) = fun _ => s := funext (fun A => A.extend.initial)
    rw [he, FiniteLaw.map_const]
  apply (baseline_online_C_R hD s _ (near_service _ (DeterministicReplay.service s P)) h₀ hist).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold Constants.C_R; positivity)
  unfold algCost historyCost
  rw [FiniteLaw.expect_sum_finset]
  apply Finset.sum_le_sum
  intro t _
  exact P.map_transport_le (fun A => A.extend.pos (hist.take t))
    (fun A => A.extend.pos (hist.take (t + 1))) d1

end GeneralizedKServer.UpperBound.UltrametricClosure

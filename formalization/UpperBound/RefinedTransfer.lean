module

public import UpperBound.RefinedParameters
public import UpperBound.StandardHistory
public import UpperBound.PhysicalConversion

/-! # Deterministic physical conversion preserving partial-standard requests

One ultrametric code target is used per original coordinate. The policy is
completed legally outside the standard class; its cost estimate is asserted
only on histories in that class.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v w

namespace Moments
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]
variable {S : DyadicScales X} {m : ℕ} {ε : ℝ}

theorem standard_position_service (A : StandardFixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (μ : ℕ → FiniteLaw (Config X)) (n : ℕ) (R : Cross X) (hstd : PartialStandard R)
    (hwidth : R.card ≤ D) (hs : 1 - ε ≤ (μ (n + 1)).mass (fun x => Serves x R)) :
    Serves (position A.toSelectorMap x₀ μ (n + 1)) R :=
  A.service _ R hstd ⟨hwidth, μ (n + 1), update_compatible hm _ _, hs⟩
end Moments

namespace MovingConverter
open MovingPools
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ} {S : DyadicScales (Targets X θ)} {m : ℕ} {ε : ℝ}
theorem standard_position_service (F : Moments.StandardFixedSelector S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hε : (D : ℝ) * θ ≤ ε) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) (r : Request X D) (hstd : PartialStandard r.options)
    (hs : servingMass (μ (n + 1)) r = 1) : Serves (position F.toSelectorMap hθ x₀ μ (n + 1)) r.options := by
  let A := pools hθ x₀ μ
  let E := fun i => QuantizedPools.encode (fun t => A t i) (n + 1)
  have hc := coded_service (A (n + 1)) E (μ (n + 1)) r hθ.le (pools_covers hθ x₀ μ n) hs
  have hserv := Moments.standard_position_service F hm zero (auxLaw hθ x₀ μ) n
    (codedCross (A (n + 1)) E r.options) (codedCross_standard _ _ hstd) ((codedCross_card _ _ _).trans r.card_le) (by
      change 1 - ε ≤ (codedLaw (A (n + 1)) E (μ (n + 1))).mass _
      linarith)
  apply serves_decode (A (n + 1)) E (fun i => QuantizedPools.decode (fun t => A t i) (n + 1))
    (fun i j => QuantizedPools.decode_encode _ (pools_initial hθ x₀ μ i) _ _ ⟨j, rfl⟩) r.options _ hserv

end MovingConverter

namespace RefinedTransfer
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
open RefinedParameters

def selector (hk : 0 < k) : Moments.StandardFixedSelector
    (DyadicScales.choose (X := MovingConverter.Targets X (theta k))) (m k) k (epsilon k) :=
  Moments.standardFixedSelector DyadicScales.choose (m_pos k) hk MovingConverter.zero
    (epsilon k) (G k) (by unfold epsilon; have := theta_pos k; positivity)
    (category hk) (selector_small k)

def position (hk : 0 < k) (x₀ : Config X) (μ : ℕ → JointLaw X) : ℕ → Config X :=
  MovingConverter.position (selector hk).toSelectorMap (theta_pos k) x₀ μ

theorem initial (hk : 0 < k) (x₀ : Config X) (μ : ℕ → JointLaw X) : position hk x₀ μ 0 = x₀ :=
  MovingConverter.position_initial _ _ _ _

theorem causal (hk : 0 < k) (x₀ : Config X) (μ ν : ℕ → JointLaw X) (n : ℕ)
    (h : ∀ t ≤ n, μ t = ν t) : position hk x₀ μ n = position hk x₀ ν n :=
  MovingConverter.position_causal _ _ _ _ _ _ h

def online (hk : 0 < k) (x₀ : Config X) (supply : List (Request X k) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) : OnlineAlg x₀ k where
  pos hist := if StandardHistory hist then
    position hk x₀ (fun t => supply (hist.take t)) hist.length
    else (followRequests x₀).pos hist
  initial := by simp only [StandardHistory.nil, ite_true, List.length_nil]; exact initial hk x₀ _
  legal hist r := by
    split_ifs with h
    · have hr := h r (List.mem_append_right _ (List.mem_singleton_self r))
      have hh := MovingConverter.standard_position_service (selector hk) (m_pos k) (theta_pos k)
        le_rfl x₀ (fun t => supply ((hist ++ [r]).take t)) hist.length r hr
        (by simpa only [List.take_of_length_le (show (hist ++ [r]).length ≤ hist.length + 1 by simp)] using! hs hist r)
      simpa only [List.length_append, List.length_singleton] using! hh
    · exact (followRequests x₀).legal hist r

theorem online_prefix (hk : 0 < k) (x₀ : Config X) (supply : List (Request X k) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) (hist : List (Request X k))
    (hstd : StandardHistory hist) (n : ℕ) (hn : n ≤ hist.length) :
    (online hk x₀ supply hs).pos (hist.take n) = position hk x₀ (fun t => supply (hist.take t)) n := by
  change (if StandardHistory (hist.take n) then _ else _) = _
  rw [ite_eq_left (hstd.take n), List.length_take, Nat.min_eq_left hn]
  apply causal
  intro t ht
  rw [List.take_take, Nat.min_eq_left ht]

theorem online_cost (hk : 0 < k) (x₀ : Config X) (supply : List (Request X k) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) (hist : List (Request X k))
    (hstd : StandardHistory hist) :
    algCost (online hk x₀ supply hs) hist =
      TransferGeometry.movement (position hk x₀ (fun t => supply (hist.take t))) hist.length := by
  unfold algCost historyCost TransferGeometry.movement
  apply Finset.sum_congr rfl
  intro t ht
  have hlt := Finset.mem_range.mp ht
  rw [online_prefix hk x₀ supply hs hist hstd t (by omega),
    online_prefix hk x₀ supply hs hist hstd (t + 1) (by omega)]

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

theorem bayesian_movement (hk : 0 < k) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => TransferGeometry.movement (position hk x₀ (Features.posteriors P obs Y ω)) N) ≤
      C_B k * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have h := MovingConverter.bayesian_movement (selector hk).toSelectorMap (m_pos k)
    (theta_pos k) (one_le_C_U hk) x₀ P obs Y href h₀ N
  simpa only [pool_size] using! h

omit [Fintype O] in
theorem deterministic_movement (hk : 0 < k) (x₀ : Config X)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    TransferGeometry.movement (position hk x₀ (fun t => P.map (Y t))) N ≤
      C_L k * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have h := MovingConverter.deterministic_movement (selector hk).toSelectorMap (m_pos k)
    (theta_pos k) (one_le_C_R hk) x₀ P Y h₀ N
  simpa only [pool_size] using! h

theorem bayesian_online_cost (hk : 0 < k) (x₀ : Config X)
    (supply : List (Request X k) → JointLaw X) (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀)
    (N : ℕ) (hist : Ω → List (Request X k)) (hlen : ∀ ω, (hist ω).length = N)
    (hstd : ∀ ω, StandardHistory (hist ω))
    (hlaw : ∀ ω, P ω ≠ 0 → ∀ t ≤ N, supply ((hist ω).take t) = Features.posteriors P obs Y ω t) :
    P.expect (fun ω => algCost (online hk x₀ supply hs) (hist ω)) ≤
      C_B k * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have he : P.expect (fun ω => algCost (online hk x₀ supply hs) (hist ω)) =
      P.expect (fun ω => TransferGeometry.movement (position hk x₀ (Features.posteriors P obs Y ω)) N) := by
    apply P.expect_congr_support
    intro ω hω
    rw [online_cost hk x₀ supply hs (hist ω) (hstd ω), hlen]
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    rw [causal hk x₀ _ _ t (fun a ha => hlaw ω hω a (by omega)),
      causal hk x₀ _ _ (t + 1) (fun a ha => hlaw ω hω a (by omega))]
  rw [he]
  exact bayesian_movement hk x₀ P obs Y href h₀ N

omit [Fintype O] in
theorem deterministic_online_cost (hk : 0 < k) (x₀ : Config X)
    (supply : List (Request X k) → JointLaw X) (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀) (hist : List (Request X k))
    (hstd : StandardHistory hist)
    (hlaw : ∀ t ≤ hist.length, supply (hist.take t) = P.map (Y t)) :
    algCost (online hk x₀ supply hs) hist ≤ C_L k *
      P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) hist.length) := by
  rw [online_cost hk x₀ supply hs hist hstd]
  have he : TransferGeometry.movement (position hk x₀ (fun t => supply (hist.take t))) hist.length =
      TransferGeometry.movement (position hk x₀ (fun t => P.map (Y t))) hist.length := by
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    rw [causal hk x₀ _ _ t (fun a ha => hlaw a (by omega)),
      causal hk x₀ _ _ (t + 1) (fun a ha => hlaw a (by omega))]
  rw [he]
  exact deterministic_movement hk x₀ P Y h₀ hist.length

end RefinedTransfer
end GeneralizedKServer.UpperBound

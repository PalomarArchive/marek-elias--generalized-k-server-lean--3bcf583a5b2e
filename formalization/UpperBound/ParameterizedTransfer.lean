module

public import UpperBound.SelectionParameters
public import UpperBound.LegalSupply

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Parameterized instantiation of the same two law-only physical conversions -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.ParameterizedTransfer
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

variable (params : SelectionParameters k D)

def selector (hD : 0 < D) : Moments.FixedSelector
    (DyadicScales.choose (X := MovingConverter.Targets X params.theta)) params.m D (D * params.theta) :=
  Moments.fixedSelector DyadicScales.choose params.m_pos hD MovingConverter.zero
    (D * params.theta) params.gamma (by have := params.theta_pos; positivity) params.category params.small

def position (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X) : ℕ → Config X :=
  MovingConverter.position (selector params hD).toSelectorMap params.theta_pos x₀ μ

def online (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) : OnlineAlg x₀ D :=
  MovingConverter.online (selector params hD) params.m_pos params.theta_pos
    le_rfl x₀ supply hs

theorem initial (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X) : position params hD x₀ μ 0 = x₀ :=
  MovingConverter.position_initial _ _ _ _

theorem causal (hD : 0 < D) (x₀ : Config X) (μ ν : ℕ → JointLaw X) (n : ℕ)
    (h : ∀ t ≤ n, μ t = ν t) : position params hD x₀ μ n = position params hD x₀ ν n :=
  MovingConverter.position_causal _ _ _ _ _ _ h

theorem online_prefix (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1)
    (hist : List (Request X D)) (n : ℕ) (hn : n ≤ hist.length) :
    (online params hD x₀ supply hs).pos (hist.take n) = position params hD x₀ (fun t => supply (hist.take t)) n :=
  MovingConverter.online_prefix _ _ _ _ _ _ _ _ _ hn

theorem online_cost (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) (hist : List (Request X D)) :
    algCost (online params hD x₀ supply hs) hist =
      TransferGeometry.movement (position params hD x₀ (fun t => supply (hist.take t))) hist.length := by
  unfold algCost historyCost TransferGeometry.movement
  apply Finset.sum_congr rfl
  intro t ht
  have hlt := Finset.mem_range.mp ht
  rw [online_prefix params hD x₀ supply hs hist t (by omega), online_prefix params hD x₀ supply hs hist (t + 1) (by omega)]

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

theorem bayesian_movement (hk : 0 < k) (hD : 0 < D) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => TransferGeometry.movement (position params hD x₀ (Features.posteriors P obs Y ω)) N) ≤
      params.C_B * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have h := MovingConverter.bayesian_movement (selector params hD).toSelectorMap params.m_pos
    params.theta_pos (params.one_le_C_U hk) x₀ P obs Y href h₀ N
  exact h

omit [Fintype O] in
theorem deterministic_movement (hk : 0 < k) (hD : 0 < D) (x₀ : Config X)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    TransferGeometry.movement (position params hD x₀ (fun t => P.map (Y t))) N ≤
      params.C_L * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have h := MovingConverter.deterministic_movement (selector params hD).toSelectorMap params.m_pos
    params.theta_pos (params.one_le_C_R hk) x₀ P Y h₀ N
  exact h

theorem bayesian_online_cost (hk : 0 < k) (hD : 0 < D) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀)
    (N : ℕ) (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N)
    (hlaw : ∀ ω, P ω ≠ 0 → ∀ t ≤ N, supply ((hist ω).take t) = Features.posteriors P obs Y ω t) :
    P.expect (fun ω => algCost (online params hD x₀ supply hs) (hist ω)) ≤
      params.C_B * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have he : P.expect (fun ω => algCost (online params hD x₀ supply hs) (hist ω)) =
      P.expect (fun ω => TransferGeometry.movement (position params hD x₀ (Features.posteriors P obs Y ω)) N) := by
    apply P.expect_congr_support
    intro ω hω
    rw [online_cost, hlen]
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    rw [causal params hD x₀ _ _ t (fun a ha => hlaw ω hω a (by omega)),
      causal params hD x₀ _ _ (t + 1) (fun a ha => hlaw ω hω a (by omega))]
  rw [he]
  exact bayesian_movement params hk hD x₀ P obs Y href h₀ N

omit [Fintype O] in
theorem deterministic_online_cost (hk : 0 < k) (hD : 0 < D) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀) (hist : List (Request X D))
    (hlaw : ∀ t ≤ hist.length, supply (hist.take t) = P.map (Y t)) :
    algCost (online params hD x₀ supply hs) hist ≤ params.C_L *
      P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) hist.length) := by
  rw [online_cost]
  have he : TransferGeometry.movement (position params hD x₀ (fun t => supply (hist.take t))) hist.length =
      TransferGeometry.movement (position params hD x₀ (fun t => P.map (Y t))) hist.length := by
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    rw [causal params hD x₀ _ _ t (fun a ha => hlaw a (by omega)),
      causal params hD x₀ _ _ (t + 1) (fun a ha => hlaw a (by omega))]
  rw [he]
  exact deterministic_movement params hk hD x₀ P Y h₀ hist.length

end GeneralizedKServer.UpperBound.ParameterizedTransfer

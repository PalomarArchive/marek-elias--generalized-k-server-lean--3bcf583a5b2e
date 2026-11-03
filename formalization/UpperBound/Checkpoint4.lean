module

public import UpperBound.CausalConverter

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Checkpoint 4 endpoints: the completely constructed baseline converter

No selector, moment-stability, gluing, rounding, or probabilistic conversion
contract is assumed here. Finite scales and the single selector are chosen once
from the coordinate spaces and the original start. Both estimates use that
same causal rule, for all finite prefixes, with zero additive term.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

def baselineRule (hD : 0 < D) (x₀ : Config X) :
    JointLawRule X D (Moments.Profile (DyadicScales.choose (X := X)) (Constants.m k D)) :=
  Moments.converter (Moments.baselineSelector DyadicScales.choose hD x₀) x₀

def baselinePosition (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) : Config X :=
  Moments.position (Moments.baselineSelector DyadicScales.choose hD x₀).toSelectorMap x₀ μ n

theorem baseline_initial (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X) :
    baselinePosition hD x₀ μ 0 = x₀ := Moments.position_zero _ _ _

theorem baseline_service (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ)
    (r : Request X D) (hs : 1 - Moments.baselineEpsilon k D ≤ servingMass (μ (n + 1)) r) :
    Serves (baselinePosition hD x₀ μ (n + 1)) r.options :=
  Moments.position_service _ (Constants.m_pos k D) x₀ μ n r.options r.card_le hs

theorem baseline_C_R (hD : 0 < D) (x₀ : Config X) (μ : ℕ → JointLaw X)
    (h₀ : μ 0 = FiniteLaw.pure x₀) (N : ℕ) :
    (∑ t ∈ Finset.range N, d1 (baselinePosition hD x₀ μ t) (baselinePosition hD x₀ μ (t + 1))) ≤
      Constants.C_R k D * ∑ t ∈ Finset.range N, W1 d1 (μ t) (μ (t + 1)) :=
  Moments.deterministic_movement _ (Constants.m_pos k D) x₀ μ h₀ N

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

theorem baseline_C_U (hD : 0 < D) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N,
      d1 (baselinePosition hD x₀ (Features.posteriors P obs Y ω) t)
        (baselinePosition hD x₀ (Features.posteriors P obs Y ω) (t + 1))) ≤
      Constants.C_U k D * P.expect (fun ω => ∑ t ∈ Finset.range N, d1 (Y t ω) (Y (t + 1) ω)) :=
  Moments.bayesian_movement _ (Constants.m_pos k D) x₀ P obs Y href h₀ N

def baselineOnline (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - Moments.baselineEpsilon k D ≤ servingMass (supply (hist ++ [r])) r) : OnlineAlg x₀ D :=
  Moments.onlineConverter (Moments.baselineSelector DyadicScales.choose hD x₀)
    (Constants.m_pos k D) x₀ supply hs

theorem baseline_online_C_R (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - Moments.baselineEpsilon k D ≤ servingMass (supply (hist ++ [r])) r)
    (h₀ : supply [] = FiniteLaw.pure x₀) (hist : List (Request X D)) :
    algCost (baselineOnline hD x₀ supply hs) hist ≤ Constants.C_R k D *
      ∑ t ∈ Finset.range hist.length, W1 d1 (supply (hist.take t)) (supply (hist.take (t + 1))) :=
  Moments.onlineConverter_cost _ (Constants.m_pos k D) x₀ supply hs h₀ hist

theorem baseline_online_C_U (hD : 0 < D) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - Moments.baselineEpsilon k D ≤ servingMass (supply (hist ++ [r])) r)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀)
    (N : ℕ) (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N)
    (hlaw : ∀ ω t, t ≤ N → supply ((hist ω).take t) = Features.posteriors P obs Y ω t) :
    P.expect (fun ω => algCost (baselineOnline hD x₀ supply hs) (hist ω)) ≤
      Constants.C_U k D * P.expect (fun ω => ∑ t ∈ Finset.range N, d1 (Y t ω) (Y (t + 1) ω)) :=
  Moments.onlineConverter_bayesian_cost _ (Constants.m_pos k D) x₀ supply hs P obs Y href h₀ N hist hlen hlaw

end GeneralizedKServer.UpperBound

module

public import UpperBound.ReferenceMovement

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The actual causal converter and its history semantics -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u

theorem Features.states_congr {A I : Type*} [Fintype A] (f : I → A → ℝ)
    (m : ℕ) (q₀ : I → Reference.Grid m) (μ ν : ℕ → FiniteLaw A) (N : ℕ)
    (h : ∀ t ≤ N, μ t = ν t) : states f m q₀ μ N = states f m q₀ ν N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [states_succ, states_succ, h (n + 1) le_rfl, ih (fun t ht => h t (by omega))]

namespace Moments
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]
variable {S : DyadicScales X} {m : ℕ} {ε : ℝ}

def converter (A : FixedSelector S m D ε) (x₀ : Config X) : JointLawRule X D (Profile S m) where
  initial := diracProfile S m x₀
  step q _ μ := let q' := Features.update (feature S) μ q; (q', A q')

theorem converter_run (A : FixedSelector S m D ε) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hist : List (Request X D)) :
    (converter A x₀).run x₀ supply hist =
      (Features.states (feature S) m (diracProfile S m x₀) (fun t => supply (hist.take t)) hist.length,
        position A.toSelectorMap x₀ (fun t => supply (hist.take t)) hist.length) := by
  induction hist using List.reverseRecOn with
  | nil => simp [converter]
  | append_singleton hist r ih =>
    have he := Features.states_congr (feature S) m (diracProfile S m x₀)
      (fun t => supply (hist.take t)) (fun t => supply ((hist ++ [r]).take t)) hist.length
      (fun t ht => by rw [List.take_append_of_le_length ht])
    rw [CausalRule.run_snoc, ih]
    simp only [converter, List.length_append, List.length_singleton, position, Features.states_succ,
      he]
    rw [List.take_of_length_le (show (hist ++ [r]).length ≤ hist.length + 1 by simp)]

theorem converter_prefix (A : FixedSelector S m D ε) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hist : List (Request X D)) (t : ℕ) (ht : t ≤ hist.length) :
    ((converter A x₀).run x₀ supply (hist.take t)).2 =
      position A.toSelectorMap x₀ (fun n => supply (hist.take n)) t := by
  rw [converter_run]
  simp only [List.length_take, Nat.min_eq_left ht]
  unfold position
  congr 1
  apply Features.states_congr
  intro n hn
  rw [List.take_take, Nat.min_eq_left hn]

theorem converter_service (A : FixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X) (hist : List (Request X D)) (r : Request X D)
    (hs : 1 - ε ≤ servingMass (supply (hist ++ [r])) r) :
    Serves ((converter A x₀).run x₀ supply (hist ++ [r])).2 r.options := by
  rw [CausalRule.run_snoc]
  exact A.service _ _ ⟨r.card_le, supply (hist ++ [r]), update_compatible hm _ _, hs⟩

def onlineConverter (A : FixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - ε ≤ servingMass (supply (hist ++ [r])) r) : OnlineAlg x₀ D :=
  (converter A x₀).toOnlineAlg x₀ supply (fun hist r => converter_service A hm x₀ supply hist r (hs hist r))

/-- The estimate applies to actual observed prefixes of one fixed online rule. -/
theorem onlineConverter_cost (A : FixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - ε ≤ servingMass (supply (hist ++ [r])) r)
    (h₀ : supply [] = FiniteLaw.pure x₀) (hist : List (Request X D)) :
    algCost (onlineConverter A hm x₀ supply hs) hist ≤
      (2 : ℝ) ^ (k + 3) * k * m * ∑ t ∈ Finset.range hist.length,
        W1 d1 (supply (hist.take t)) (supply (hist.take (t + 1))) := by
  have he : algCost (onlineConverter A hm x₀ supply hs) hist =
      ∑ t ∈ Finset.range hist.length,
        d1 (position A.toSelectorMap x₀ (fun n => supply (hist.take n)) t)
          (position A.toSelectorMap x₀ (fun n => supply (hist.take n)) (t + 1)) := by
    unfold algCost historyCost
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    change d1 ((converter A x₀).run x₀ supply (hist.take t)).2
      ((converter A x₀).run x₀ supply (hist.take (t + 1))).2 = _
    rw [converter_prefix A x₀ supply hist t (by omega), converter_prefix A x₀ supply hist (t + 1) (by omega)]
  rw [he]
  exact deterministic_movement A.toSelectorMap hm x₀ _ (by simpa using! h₀) hist.length

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

/-- Histories may depend on the outcome. Equality of their supplied laws with
the actual posteriors connects the Bayesian estimate to this same online rule. -/
theorem onlineConverter_bayesian_cost (A : FixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, 1 - ε ≤ servingMass (supply (hist ++ [r])) r)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀)
    (N : ℕ) (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N)
    (hlaw : ∀ ω t, t ≤ N → supply ((hist ω).take t) = Features.posteriors P obs Y ω t) :
    P.expect (fun ω => algCost (onlineConverter A hm x₀ supply hs) (hist ω)) ≤
      (64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2 *
        P.expect (fun ω => ∑ t ∈ Finset.range N, d1 (Y t ω) (Y (t + 1) ω)) := by
  have he (ω : Ω) : algCost (onlineConverter A hm x₀ supply hs) (hist ω) =
      ∑ t ∈ Finset.range N, d1 (position A.toSelectorMap x₀ (Features.posteriors P obs Y ω) t)
        (position A.toSelectorMap x₀ (Features.posteriors P obs Y ω) (t + 1)) := by
    have hp (t : ℕ) (ht : t ≤ N) :
        ((converter A x₀).run x₀ supply ((hist ω).take t)).2 =
          position A.toSelectorMap x₀ (Features.posteriors P obs Y ω) t := by
      rw [converter_prefix A x₀ supply (hist ω) t (by rw [hlen]; exact ht)]
      unfold position
      congr 1
      exact Features.states_congr _ _ _ _ _ t (fun n hn => hlaw ω n (hn.trans ht))
    unfold algCost historyCost
    rw [hlen]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    change d1 ((converter A x₀).run x₀ supply ((hist ω).take t)).2
      ((converter A x₀).run x₀ supply ((hist ω).take (t + 1))).2 = _
    rw [hp t (by omega), hp (t + 1) (by omega)]
  simp only [he]
  exact bayesian_movement A.toSelectorMap hm x₀ P obs Y href h₀ N

end Moments
end GeneralizedKServer.UpperBound

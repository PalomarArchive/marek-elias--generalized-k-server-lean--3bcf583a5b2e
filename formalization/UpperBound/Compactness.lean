module

public import UpperBound.FiniteActionCompactness
public import UpperBound.ActionPolicy
public import UpperBound.FiniteRestriction
public import UpperBound.Target

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Uniform finite-metric competitiveness extends to arbitrary metrics

Finite restrictions preserve the original benchmark. Every finite family of
word constraints is satisfied by one policy, hence one action assignment. Finite
action compactness then supplies one policy for all words and shared prefixes.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound
universe u
namespace ArbitraryMetrics
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

theorem finite_family (c : ℝ) (hc : 0 ≤ c) (hfinite : FiniteMetricTarget.{u} k D c)
    (s : Config X) (words : Finset (List (Request X D))) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ ∀ σ ∈ words, algCost A σ ≤ c * optCost s σ := by
  let S := FiniteRestriction.spaces s words
  let s' := FiniteRestriction.start s words
  obtain ⟨B, hB⟩ := hfinite (Restricted.Space S) s'
  let A : OnlineAlg s D := Restricted.extend S B
  refine ⟨lazify A, lazify_isLazy A, ?_⟩
  intro σ hσ
  obtain ⟨τ, hτ⟩ := FiniteRestriction.word_preimage s words σ hσ
  apply (lazify_cost_le A σ).trans
  rw [← hτ]
  change algCost (Restricted.extend S B) (Restricted.liftWord S τ) ≤ c * optCost s (Restricted.liftWord S τ)
  rw [Restricted.extend_cost]
  have he : optCost s (Restricted.liftWord S τ) = optCost s' τ := Restricted.optimum_eq S s' τ
  rw [he]
  exact (strictCompetitive_iff_optCost B c hc).mp hB τ

theorem finite_assignments (hD : 0 < D) (c : ℝ) (hc : 0 ≤ c) (hfinite : FiniteMetricTarget.{u} k D c)
    (s : Config X) (words : Finset (List (Request X D))) :
    ∃ a : List (Request X D) → Fin D, ∀ σ ∈ words, algCost (ActionPolicy.algorithm s a) σ ≤ c * optCost s σ := by
  obtain ⟨A, hlazy, hA⟩ := finite_family c hc hfinite s words
  exact ⟨ActionPolicy.encode hD A hlazy, fun σ hσ => by rw [ActionPolicy.cost_encode]; exact hA σ hσ⟩

theorem exists_assignment (hD : 0 < D) (c : ℝ) (hc : 0 ≤ c) (hfinite : FiniteMetricTarget.{u} k D c)
    (s : Config X) :
    ∃ a : List (Request X D) → Fin D, ∀ σ, algCost (ActionPolicy.algorithm s a) σ ≤ c * optCost s σ := by
  apply FiniteActionCompactness.exists_assignment
  · intro σ
    refine ⟨ActionPolicy.coordinates σ, ?_⟩
    intro a b hab
    rw [ActionPolicy.cost_congr s a b σ hab]
  · exact finite_assignments hD c hc hfinite s

end ArbitraryMetrics

/-- No finiteness, compactness, boundedness, or countability hypothesis is
placed on the original coordinate spaces. The conclusion is strict and lazy. -/
theorem finite_to_arbitrary {k D : ℕ} (hD : 0 < D) (c : ℝ) (hc : 0 ≤ c)
    (hfinite : FiniteMetricTarget.{u} k D c) {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A c := by
  obtain ⟨a, ha⟩ := ArbitraryMetrics.exists_assignment hD c hc hfinite s
  exact ⟨ActionPolicy.algorithm s a, ActionPolicy.algorithm_lazy s a,
    (strictCompetitive_iff_optCost _ c hc).mpr ha⟩

end GeneralizedKServer.UpperBound

module

public import UpperBound.Constants
public import UpperBound.Lazification
public import UpperBound.Specialization
public import UpperBound.Causality

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Reviewed targets and independent semantic expansions

These propositions specify the construction. They are definitions, not axioms.
`baseline_finite` in `Checkpoint7.lean` proves the baseline
target using the conversion, minimax, replay, and charged restart construction.
Strict competitiveness has zero additive term. The policy is chosen before the
request word and receives no horizon. The factor mentions only `k` and `D`.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

universe u
variable {k D : ℕ} {X : Fin k → Type u}

def InstanceTarget [∀ i, MetricSpace (X i)] (s : Config X) (D : ℕ) (c : ℝ) : Prop :=
  ∃ A : OnlineAlg s D, StrictCompetitive A c

def FiniteMetricTarget (k D : ℕ) (c : ℝ) : Prop :=
  ∀ (X : Fin k → Type u) [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)] (s : Config X),
    InstanceTarget s D c

/-- The mathematical existence part of Theorem 2.1, equations (1)--(4).
The start itself witnesses that every coordinate space is nonempty. -/
def BaselineFiniteTarget : Prop :=
  ∀ k D : ℕ, 0 < k → 0 < D → FiniteMetricTarget.{u} k D (Constants.factor k D)

/-- Intermediate Section 9 target: one policy per horizon, valid on all prefixes. -/
def HorizonTarget [∀ i, MetricSpace (X i)] (s : Config X) (D : ℕ) (c : ℝ) : Prop :=
  ∀ T : ℕ, ∃ A : HorizonAlg s D T, A.StrictCompetitive c

section Metric
variable [∀ i, MetricSpace (X i)]

theorem instanceTarget_iff_optCost (s : Config X) (c : ℝ) (hc : 0 ≤ c) :
    InstanceTarget s D c ↔ ∃ A : OnlineAlg s D, ∀ σ, algCost A σ ≤ c * optCost s σ := by
  exact exists_congr fun A => strictCompetitive_iff_optCost A c hc

theorem instanceTarget_iff_lazy (s : Config X) (c : ℝ) :
    InstanceTarget s D c ↔ ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A c := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨lazify A, lazify_isLazy A, lazify_strictCompetitive hA⟩
  · rintro ⟨A, _, hA⟩; exact ⟨A, hA⟩

/-- An independent expansion of the endpoint into raw history functions,
serving vertices and coordinate sums. Both paths start at the same `s`. -/
theorem instanceTarget_iff_literal (s : Config X) (c : ℝ) :
    InstanceTarget s D c ↔
      ∃ a : List (Request X D) → Config X,
        a [] = s ∧
        (∀ hist r, ∃ p ∈ r.options, a (hist ++ [r]) p.1 = p.2) ∧
        ∀ (σ : List (Request X D)) (p : Fin (σ.length + 1) → Config X),
          p 0 = s → (∀ t : Fin σ.length, ∃ q ∈ (σ.get t).options, p t.succ q.1 = q.2) →
          (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
            c * (∑ t : Fin σ.length, ∑ i, dist (p t.castSucc i) (p t.succ i)) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.pos, A.initial, A.legal, ?_⟩
    intro σ p h₀ hp
    have h := hA σ (Trace.ofVertices σ p hp)
    rw [Trace.ofVertices_cost s σ p h₀ hp] at h
    exact h
  · rintro ⟨a, initial, legal, bound⟩
    let A : OnlineAlg s D := ⟨a, initial, legal⟩
    refine ⟨A, fun σ P => ?_⟩
    have h := bound σ (P.vertices s) (P.vertices_zero s) (P.vertices_legal s)
    rw [P.cost_eq_sum s]
    exact h

end Metric
end GeneralizedKServer.UpperBound

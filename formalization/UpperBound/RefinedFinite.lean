module

public import UpperBound.RefinedClosure
public import UpperBound.StandardCorollaries

/-! # The refined explicit deterministic factor on finite metric spaces

The guarantee applies to partial-standard crosses, hence to ordinary tuple
requests. It is strict, lazy, and independent of the eventual horizon.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)]

theorem refined_finite (hk : 0 < k) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ hist : List (Request X k), StandardHistory hist →
      ∀ tr : Trace hist, algCost A hist ≤ (RefinedParameters.fnew k : ℝ) * tr.cost s := by
  let (i : Fin k) : Fintype (X i) := Fintype.ofFinite (X i)
  exact RefinedClosure.finite_competitive hk s

/-- A literal tuple-history formulation, with the original k named coordinates. -/
theorem refined_finite_standard (hk : 0 < k) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest hk))),
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (RefinedParameters.fnew k : ℝ) * P.cost s := by
  obtain ⟨A, hlazy, hA⟩ := refined_finite hk s
  refine ⟨StandardRequests.position hk A, StandardRequests.initial hk A,
    StandardRequests.legal hk A, StandardRequests.lazy hk A hlazy, ?_⟩
  intro σ P
  have hstd : StandardHistory (σ.map (tupleRequest hk)) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact PartialStandard.tuple x
  have h := hA (σ.map (tupleRequest hk)) hstd P
  simpa only [algCost, historyCost, d1, List.length_map, ← List.map_take, StandardRequests.position] using! h

end GeneralizedKServer.UpperBound

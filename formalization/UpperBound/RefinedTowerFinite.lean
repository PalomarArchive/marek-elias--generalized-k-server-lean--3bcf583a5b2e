module

public import UpperBound.RefinedFinite
public import UpperBound.RefinedFactor

/-! # Deterministic height-k+4 bound on finite metric spaces

This specializes the already constructed strict, lazy policy using the proved
numerical estimate. Arbitrary-space and positive-weight exports follow later.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
open TowerLowerBound (tower)
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)]

theorem refined_tower_finite (hk : 2 ≤ k) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ hist : List (Request X k), StandardHistory hist →
      ∀ tr : Trace hist, algCost A hist ≤ (tower (k + 4) : ℝ) * tr.cost s := by
  obtain ⟨A, hlazy, hA⟩ := refined_finite (by omega : 0 < k) s
  refine ⟨A, hlazy, fun hist hstd tr => (hA hist hstd tr).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (travelCost_nonneg s tr.path)
  exact_mod_cast RefinedParameters.factor_le_tower hk

theorem refined_tower_finite_standard (hk : 2 ≤ k) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest (by omega : 0 < k)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (tower (k + 4) : ℝ) * P.cost s := by
  obtain ⟨a, hzero, hlegal, hlazy, hA⟩ := refined_finite_standard (by omega : 0 < k) s
  refine ⟨a, hzero, hlegal, hlazy, fun σ P => (hA σ P).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (travelCost_nonneg s P.path)
  exact_mod_cast RefinedParameters.factor_le_tower hk

end GeneralizedKServer.UpperBound

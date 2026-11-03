module

public import UpperBound.RefinedCompactness
public import UpperBound.StandardCorollaries

/-! # Final refined deterministic upper bound: arbitrary metrics and positive weights

The prescribed start, original named coordinates, strict comparison, laziness,
and horizon independence are explicit. The diagonal specialization is weighted
k-server on one common metric space. No randomized guarantee is asserted.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

theorem refined_weighted (hk : 0 < k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ,
        (∑ t ∈ Finset.range σ.length, ∑ i,
          w i * dist (A.pos (σ.take t) i) (A.pos (σ.take (t + 1)) i)) ≤
          (RefinedParameters.fnew k : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := @refined_arbitrary k hk X (weightedMetrics w hw) s
  refine ⟨A, hlazy, fun σ hσ P => ?_⟩
  have h := hA σ hσ P
  rw [scaled_algCost w hw A σ, scaled_traceCost w hw P s] at h
  exact h

theorem refined_tower_weighted (hk : 2 ≤ k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ,
        (∑ t ∈ Finset.range σ.length, ∑ i,
          w i * dist (A.pos (σ.take t) i) (A.pos (σ.take (t + 1)) i)) ≤
          (TowerLowerBound.tower (k + 4) : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := @refined_tower_arbitrary k hk X (weightedMetrics w hw) s
  refine ⟨A, hlazy, fun σ hσ P => ?_⟩
  have h := hA σ hσ P
  rw [scaled_algCost w hw A σ, scaled_traceCost w hw P s] at h
  exact h

/-- The exact expression (12), before weakening to a tower. -/
theorem refined_standard_weighted (hk : 0 < k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest hk))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (RefinedParameters.fnew k : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := refined_weighted hk w hw s
  refine ⟨StandardRequests.position hk A, StandardRequests.initial hk A,
    StandardRequests.legal hk A, StandardRequests.lazy hk A hlazy, ?_⟩
  intro σ P
  have hstd : StandardHistory (σ.map (tupleRequest hk)) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact PartialStandard.tuple x
  have h := hA (σ.map (tupleRequest hk)) hstd P
  rw [StandardRequests.weighted_cost] at h
  exact h

/-- Theorem 1.1: strict deterministic tower(k+4) competitiveness, fully discharged. -/
theorem refined_tower_standard_weighted (hk : 2 ≤ k)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (TowerLowerBound.tower (k + 4) : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := refined_tower_weighted hk w hw s
  have hk' : 0 < k := by omega
  refine ⟨StandardRequests.position hk' A, StandardRequests.initial hk' A,
    StandardRequests.legal hk' A, StandardRequests.lazy hk' A hlazy, ?_⟩
  intro σ P
  have hstd : StandardHistory (σ.map (tupleRequest hk')) := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact PartialStandard.tuple x
  have h := hA (σ.map (tupleRequest hk')) hstd P
  rw [StandardRequests.weighted_cost] at h
  exact h

/-- Weighted k-server: one point request, k named weighted servers in one metric. -/
theorem refined_tower_weighted_servers {Y : Type u} [MetricSpace Y] (hk : 2 ≤ k)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Fin k → Y) :
    ∃ a : List Y → (Fin k → Y),
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r) ∧
      (∀ hist r,
        ((∃ i, a hist i = r) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i r)) ∧
      ∀ (σ : List Y)
        (P : Trace ((σ.map (fun r => (fun _ : Fin k => r))).map (tupleRequest (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (TowerLowerBound.tower (k + 4) : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨a, hzero, hlegal, hlazy, hA⟩ := refined_tower_standard_weighted (X := fun _ => Y) hk w hw s
  let diagonal : Y → (Fin k → Y) := fun r _ => r
  refine ⟨fun hist => a (hist.map diagonal), ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_nil] using hzero
  · intro hist r
    simpa only [List.map_append, List.map_cons, List.map_nil] using hlegal (hist.map diagonal) (diagonal r)
  · intro hist r
    simpa only [List.map_append, List.map_cons, List.map_nil] using hlazy (hist.map diagonal) (diagonal r)
  · intro σ P
    simpa only [List.length_map, ← List.map_take] using hA (σ.map diagonal) P

end GeneralizedKServer.UpperBound

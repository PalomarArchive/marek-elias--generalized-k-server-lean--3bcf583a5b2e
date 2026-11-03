module

public import UpperBound.Checkpoint8

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Standard tuple requests and arbitrary positive weights

The policy has one named physical coordinate in each original metric space.
All comparison traces start at the same prescribed configuration. Weights are
absorbed into genuine metrics and then expanded back into explicit costs.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u
variable {k D : ℕ} {X : Fin k → Type u}

namespace StandardRequests

def position (hk : 0 < k) {s : Config X} (A : OnlineAlg s k) (hist : List (Config X)) : Config X :=
  A.pos (hist.map (tupleRequest hk))

@[simp] theorem initial (hk : 0 < k) {s : Config X} (A : OnlineAlg s k) : position hk A [] = s := A.initial

theorem legal (hk : 0 < k) {s : Config X} (A : OnlineAlg s k) (hist : List (Config X)) (r : Config X) :
    ∃ i, position hk A (hist ++ [r]) i = r i := by
  have hh := A.legal (hist.map (tupleRequest hk)) (tupleRequest hk r)
  exact (serves_tupleCross _ r).mp (by simpa only [position, List.map_append, List.map_cons, List.map_nil] using! hh)

theorem lazy (hk : 0 < k) {s : Config X} (A : OnlineAlg s k) (hA : IsLazy A) (hist : List (Config X)) (r : Config X) :
    ((∃ i, position hk A hist i = r i) → position hk A (hist ++ [r]) = position hk A hist) ∧
    ((¬ ∃ i, position hk A hist i = r i) → ∃ i,
      position hk A (hist ++ [r]) = Function.update (position hk A hist) i (r i)) := by
  have hh := hA (hist.map (tupleRequest hk)) (tupleRequest hk r)
  have he : position hk A (hist ++ [r]) = A.pos (hist.map (tupleRequest hk) ++ [tupleRequest hk r]) := by
    simp only [position, List.map_append, List.map_cons, List.map_nil]
  constructor
  · intro hs
    rw [he]
    exact hh.1 ((serves_tupleCross _ r).mpr hs)
  · intro hs
    have hn : ¬ Serves (A.pos (hist.map (tupleRequest hk))) (tupleRequest hk r).options :=
      fun h => hs ((serves_tupleCross _ r).mp h)
    obtain ⟨p, hp, _, hz⟩ := hh.2 hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨i, by rw [he]; exact hz⟩

variable [∀ i, MetricSpace (X i)]

theorem weighted_cost (hk : 0 < k) (w : Fin k → ℝ) {s : Config X} (A : OnlineAlg s k) (σ : List (Config X)) :
    (∑ t ∈ Finset.range (σ.map (tupleRequest hk)).length, ∑ i,
      w i * dist (A.pos ((σ.map (tupleRequest hk)).take t) i) (A.pos ((σ.map (tupleRequest hk)).take (t + 1)) i)) =
      ∑ t ∈ Finset.range σ.length, ∑ i,
        w i * dist (position hk A (σ.take t) i) (position hk A (σ.take (t + 1)) i) := by
  simp only [List.length_map, ← List.map_take, position]

end StandardRequests

variable [∀ i, MetricSpace (X i)]

theorem self_contained_weighted (hk : 0 < k) (hD : 0 < D)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ ∀ (σ : List (Request X D)) (P : Trace σ),
      (∑ t ∈ Finset.range σ.length, ∑ i,
        w i * dist (A.pos (σ.take t) i) (A.pos (σ.take (t + 1)) i)) ≤
          (BalancedParameters.factor k D : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := @self_contained_arbitrary k D hk hD X (weightedMetrics w hw) s
  refine ⟨A, hlazy, fun σ P => ?_⟩
  have h := hA σ P
  rw [scaled_algCost w hw A σ, scaled_traceCost w hw P s] at h
  exact h

/-- Theorem 12.3 with the self-contained factor: arbitrary metric spaces,
standard tuple requests, arbitrary positive weights, lazy service, and strict
comparison against the original named-server traces from the same start. -/
theorem fsc_standard_weighted (hk : 0 < k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest hk))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (BalancedParameters.fsc k : ℝ) * weightedTravelCost w s P.path := by
  obtain ⟨A, hlazy, hA⟩ := self_contained_weighted hk hk w hw s
  refine ⟨StandardRequests.position hk A, StandardRequests.initial hk A,
    StandardRequests.legal hk A, StandardRequests.lazy hk A hlazy, ?_⟩
  intro σ P
  have h := hA (σ.map (tupleRequest hk)) P
  rw [StandardRequests.weighted_cost] at h
  exact h

end GeneralizedKServer.UpperBound

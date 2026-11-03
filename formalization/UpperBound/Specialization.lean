module

public import UpperBound.Trace

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Standard tuple requests and positive movement weights -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

universe u
variable {k D : ℕ} {X : Fin k → Type u}

def tupleCross (r : Config X) : Cross X :=
  Finset.univ.map ⟨fun i => ⟨i, r i⟩, fun _ _ h => congrArg Sigma.fst h⟩

@[simp] theorem tupleCross_card (r : Config X) : (tupleCross r).card = k := by
  simp [tupleCross]

theorem tupleCross_nonempty (hk : 0 < k) (r : Config X) : (tupleCross r).Nonempty := by
  exact ⟨⟨⟨0, hk⟩, r ⟨0, hk⟩⟩, Finset.mem_map.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩

def tupleRequest (hk : 0 < k) (r : Config X) : Request X k :=
  ⟨tupleCross r, tupleCross_nonempty hk r, by simp⟩

theorem serves_tupleCross (x r : Config X) : Serves x (tupleCross r) ↔ ∃ i, x i = r i := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨i, h⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, r i⟩, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

/-- No coordinate types or point identifications change under positive scaling. -/
def scaledMetric (Y : Type u) [MetricSpace Y] (w : ℝ) (hw : 0 < w) : MetricSpace Y where
  dist x y := w * dist x y
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hw.le
  eq_of_dist_eq_zero h := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hw.ne')

section Weights
variable [inst : ∀ i, MetricSpace (X i)] (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)

def weightedMetrics : (i : Fin k) → MetricSpace (X i) := fun i => scaledMetric (X i) (w i) (hw i)

def weightedD1 (x y : Config X) : ℝ := ∑ i, w i * dist (x i) (y i)

theorem scaled_d1 (x y : Config X) :
    @d1 k X (weightedMetrics w hw) x y = weightedD1 w x y := rfl

def weightedTravelCost (s : Config X) : List (Config X) → ℝ
  | [] => 0
  | x :: xs => weightedD1 w s x + weightedTravelCost x xs

theorem scaled_travelCost (s : Config X) (xs : List (Config X)) :
    @travelCost k X (weightedMetrics w hw) s xs = weightedTravelCost w s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => change weightedD1 w s x + _ = weightedD1 w s x + _; rw [ih]

theorem scaled_traceCost {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    @Trace.cost k D X (weightedMetrics w hw) σ P s = weightedTravelCost w s P.path :=
  scaled_travelCost w hw s P.path

theorem scaled_algCost {s : Config X} (A : OnlineAlg s D) (σ : List (Request X D)) :
    @algCost k D X (weightedMetrics w hw) s A σ =
      ∑ t ∈ Finset.range σ.length, ∑ i,
        w i * dist (A.pos (σ.take t) i) (A.pos (σ.take (t + 1)) i) := rfl

end Weights
end GeneralizedKServer.UpperBound

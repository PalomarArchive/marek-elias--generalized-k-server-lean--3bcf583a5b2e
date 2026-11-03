module

public import UpperBound.TrackerProcess
public import UpperBound.PoolTransport

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Pool endpoint movement is bounded by the full replacement trace -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace PosteriorTracker
variable {X : Type*} [MetricSpace X] {P : ℕ}

theorem finalPool_movement (A : Fin P → X) (tr : List (Fin P × X)) :
    (∑ j, dist (A j) (finalPool A tr j)) ≤ traceCost A tr := by
  classical
  induction tr generalizing A with
  | nil => simp [finalPool, traceCost]
  | cons m tr ih =>
    change (∑ j, dist (A j) (finalPool (Function.update A m.1 m.2) tr j)) ≤
      dist (A m.1) m.2 + traceCost (Function.update A m.1 m.2) tr
    calc
      _ ≤ ∑ j, (dist (A j) (Function.update A m.1 m.2 j) +
          dist (Function.update A m.1 m.2 j) (finalPool (Function.update A m.1 m.2) tr j)) :=
        Finset.sum_le_sum (fun j _ => dist_triangle _ _ _)
      _ = dist (A m.1) m.2 + ∑ j,
          dist (Function.update A m.1 m.2 j) (finalPool (Function.update A m.1 m.2) tr j) := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single m.1]
        · simp
        · intro j _ hj; simp [Function.update_of_ne hj]
        · simp
      _ ≤ _ := add_le_add_right (ih _) _

end PosteriorTracker
namespace PoolKernel
variable {X : Type*} [MetricSpace X] {P : ℕ} [NeZero P]

theorem movement_le_sum (A B : Fin P → X) : movement A B ≤ ∑ j, dist (A j) (B j) := by
  apply Finset.sup'_le
  intro j _
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ _)

theorem movement_le_trace (A : Fin P → X) (tr : List (Fin P × X)) :
    movement A (PosteriorTracker.finalPool A tr) ≤ PosteriorTracker.traceCost A tr :=
  (movement_le_sum _ _).trans (PosteriorTracker.finalPool_movement _ _)

end PoolKernel
end GeneralizedKServer.UpperBound

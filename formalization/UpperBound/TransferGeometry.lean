module

public import UpperBound.Checkpoint6

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Pathwise transfer bounds, before taking any expectations -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.TransferGeometry
universe u
variable {k P : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
open MovingPools

abbrev Target := CodedProcess.Targets X P

def encode (A : ℕ → Pool X P) (n : ℕ) (z : Config X) : Config (Target (X := X) (P := P)) :=
  fun i => QuantizedPools.encode (fun t => A t i) n (z i)

def decode (A : ℕ → Pool X P) (n : ℕ) (z : Config (Target (X := X) (P := P))) : Config X :=
  fun i => QuantizedPools.decode (fun t => A t i) n (z i)

def movement (Z : ℕ → Config X) (N : ℕ) : ℝ := ∑ t ∈ Finset.range N, d1 (Z t) (Z (t + 1))
def poolCost (A : ℕ → Pool X P) (N : ℕ) : ℝ := ∑ t ∈ Finset.range N, ∑ i, ∑ j, dist (A t i j) (A (t + 1) i j)
def maxCost (A : ℕ → Pool X P) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ i, PoolKernel.movement (A t i) (A (t + 1) i)
def radiusCost (A : ℕ → Pool X P) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ i, QuantizedPools.changeRadius (fun t => A t i) t

omit [NeZero P] [∀ i, Fintype (X i)] in
theorem movement_nonneg (Z : ℕ → Config X) (N : ℕ) : 0 ≤ movement Z N :=
  Finset.sum_nonneg (fun _ _ => d1_nonneg _ _)

omit [NeZero P] [∀ i, Fintype (X i)] in
theorem poolCost_nonneg (A : ℕ → Pool X P) (N : ℕ) : 0 ≤ poolCost A N :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)))

omit [∀ i, Fintype (X i)] in
theorem maxCost_le (A : ℕ → Pool X P) (N : ℕ) : maxCost A N ≤ poolCost A N :=
  Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => PoolKernel.movement_le_sum _ _))

omit [∀ i, Fintype (X i)] in
theorem radiusCost_le (A : ℕ → Pool X P) (hA : ∀ i a b, A 0 i a = A 0 i b) (N : ℕ) :
    radiusCost A N ≤ 16 * (P - 1 : ℕ) * poolCost A N := by
  calc
    _ = ∑ i, ∑ t ∈ Finset.range N, QuantizedPools.changeRadius (fun t => A t i) t := Finset.sum_comm
    _ ≤ ∑ i, 16 * (P - 1 : ℕ) * ∑ t ∈ Finset.range N, ∑ j, dist (A t i j) (A (t + 1) i j) :=
      Finset.sum_le_sum (fun i _ => QuantizedPools.total_change_budget (fun t => A t i) (hA i) N)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl

theorem encode_movement (A : ℕ → Pool X P) (hA : ∀ i a b, A 0 i a = A 0 i b)
    (Z : ℕ → Config X) (hZ : ∀ n i, ∃ j, A n i j = Z n i) (N : ℕ) :
    movement (fun n => encode A n (Z n)) N ≤
      8 * movement Z N + (16 * (P : ℝ) - 8) * poolCost A N := by
  have hs : movement (fun n => encode A n (Z n)) N ≤
      8 * movement Z N + 8 * maxCost A N + radiusCost A N := by
    unfold movement d1 maxCost radiusCost
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    exact Finset.sum_le_sum (fun i _ => QuantizedPools.encode_step (fun n => A n i)
      (hA i) t _ _ (hZ t i) (hZ (t + 1) i))
  have hr := radiusCost_le A hA N
  have hm := maxCost_le A N
  have hP : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by rw [Nat.cast_sub (NeZero.pos P), Nat.cast_one]
  rw [hP] at hr
  linarith

theorem decode_movement (A : ℕ → Pool X P) (hA : ∀ i a b, A 0 i a = A 0 i b)
    (Z : ℕ → Config (Target (X := X) (P := P))) (N : ℕ) :
    movement (fun n => decode A n (Z n)) N ≤
      (P - 1 : ℕ) * movement Z N + (16 * (P - 1 : ℕ) ^ 2 + 1) * poolCost A N := by
  have hs : movement (fun n => decode A n (Z n)) N ≤
      maxCost A N + (P - 1 : ℕ) * (movement Z N + radiusCost A N) := by
    unfold movement d1 maxCost radiusCost
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    simpa only [decode, mul_add] using! QuantizedPools.decode_step (fun n => A n i) (hA i) t (Z t i) (Z (t + 1) i)
  have hr := mul_le_mul_of_nonneg_left (radiusCost_le A hA N) (Nat.cast_nonneg (P - 1) : (0 : ℝ) ≤ (P - 1 : ℕ))
  have hm := maxCost_le A N
  nlinarith

end GeneralizedKServer.UpperBound.TransferGeometry

module

public import UpperBound.CodedProcess

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Extending a finite hidden path by keeping its last state -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.FiniteTime

def clamp (N n : ℕ) : Fin (N + 1) := ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] theorem clamp_zero (N : ℕ) : clamp N 0 = 0 := by apply Fin.ext; simp [clamp]

theorem clamp_val (N n : ℕ) (hn : n ≤ N) : (clamp N n).val = n := Nat.min_eq_left hn

@[simp] theorem clamp_fin {N : ℕ} (t : Fin (N + 1)) : clamp N t.val = t := by
  apply Fin.ext
  exact clamp_val N t.val (by omega)

def extend {S : Type*} {N : ℕ} (Z : Fin (N + 1) → S) (n : ℕ) : S := Z (clamp N n)

@[simp] theorem extend_fin {S : Type*} {N : ℕ} (Z : Fin (N + 1) → S) (t : Fin (N + 1)) :
    extend Z t.val = Z t := by simp [extend]

theorem movement {S : Type*} {N : ℕ} (d : S → S → ℝ) (Z : Fin (N + 1) → S) :
    (∑ t ∈ Finset.range N, d (extend Z t) (extend Z (t + 1))) =
      ∑ t : Fin N, d (Z t.castSucc) (Z t.succ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t _
  change d (extend Z t.castSucc.val) (extend Z t.succ.val) = _
  simp only [extend_fin]

theorem sum_range {N : ℕ} (f : ℕ → ℝ) : (∑ t : Fin N, f t.val) = ∑ t ∈ Finset.range N, f t :=
  Fin.sum_univ_eq_sum_range f N

end GeneralizedKServer.UpperBound.FiniteTime

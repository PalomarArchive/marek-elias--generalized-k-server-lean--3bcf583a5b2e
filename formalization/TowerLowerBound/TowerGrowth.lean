module

public import TowerLowerBound.Counts
public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Symbolic tower growth. The strengthened induction starts at dimension two;
the resulting height-`k` comparison starts at `k = 3`, not at `k = 2`. -/

namespace GeneralizedKServer.TowerLowerBound

theorem tower_pos (j : ℕ) : 0 < tower j := by
  cases j with
  | zero => decide
  | succ j => exact Nat.pow_pos (by decide)

theorem pow_N_le_N_succ (j : ℕ) : 2 ^ N j ≤ N (j + 1) := by
  change 2 ^ N j ≤ N j * 2 ^ N j
  simpa only [one_mul] using! Nat.mul_le_mul_right (2 ^ N j) (one_le_N j)

/-- Strengthened induction avoids a lost unit when subtracting in `H`. -/
theorem tower_add_one_le_N (j : ℕ) (hj : 2 ≤ j) : tower j + 1 ≤ N j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have exponent : 2 ^ (tower j + 1) ≤ 2 ^ N j := Nat.pow_le_pow_right (by decide) ih
    calc
      tower (j + 1) + 1 ≤ 2 * tower (j + 1) := by have := tower_pos (j + 1); omega
      _ = 2 ^ (tower j + 1) := by rw [tower_succ, Nat.pow_succ]; omega
      _ ≤ 2 ^ N j := exponent
      _ ≤ N (j + 1) := pow_N_le_N_succ j

theorem tower_le_N_sub_one (j : ℕ) (hj : 2 ≤ j) : tower j ≤ N j - 1 := by
  have := tower_add_one_le_N j hj
  omega

/-- The tower convention is `tower 0 = 1`, `tower (j+1) = 2 ^ tower j`. -/
theorem tower_le_H (k : ℕ) (hk : 3 ≤ k) : tower k ≤ H k := by
  have hindex : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  calc
    tower k = tower (k - 1 + 1) := congrArg tower hindex.symm
    _ = 2 ^ tower (k - 1) := rfl
    _ ≤ 2 ^ (N (k - 1) - 1) :=
      Nat.pow_le_pow_right (by decide) (tower_le_N_sub_one (k - 1) (by omega))
    _ = H k := rfl

/-- The excluded dimension really fails the tower comparison. -/
theorem H_two_lt_tower_two : H 2 < tower 2 := by decide

end GeneralizedKServer.TowerLowerBound

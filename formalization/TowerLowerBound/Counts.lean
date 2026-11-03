module

public import Mathlib.Data.Nat.Basic

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Symbolic counts used by the recursive labels. Their cardinality is proved in
`Labels.lean`; the symbolic tower comparison is proved in `TowerGrowth.lean`. -/

namespace GeneralizedKServer.TowerLowerBound

def N : ℕ → ℕ
  | 0 => 1
  | j + 1 => N j * 2 ^ N j

def tower : ℕ → ℕ := Nat.rec 1 (fun _ t => Nat.pow 2 t)

@[simp] theorem tower_zero : tower 0 = 1 := rfl

@[simp] theorem tower_succ (j : ℕ) : tower (j + 1) = 2 ^ tower j := rfl

def H (k : ℕ) : ℕ := 2 ^ (N (k - 1) - 1)

theorem N_pos (j : ℕ) : 0 < N j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos ih (Nat.pow_pos (by decide))

theorem one_le_N (j : ℕ) : 1 ≤ N j := N_pos j

theorem H_pos (k : ℕ) : 0 < H k := Nat.pow_pos (by decide)

end GeneralizedKServer.TowerLowerBound

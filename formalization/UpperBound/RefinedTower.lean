module

public import UpperBound.SupportGrowth
public import TowerLowerBound.Counts

/-! # Integer forms of the three tower bounds in equation (9)

The tower convention is shared with the lower bound: T_0 = 1, T_(n+1) = 2^T_n.
Cubing or squaring expresses the paper's fractional powers exactly over naturals.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.SupportRecurrence
open TowerLowerBound (tower tower_succ tower_zero)

theorem H_eq_P_mul {k : ℕ} (hk : 1 ≤ k) : H k = P k * (b k + 1) := by
  rw [H_eq_prod, Finset.prod_Ico_succ_top hk, P_eq_prod]
  simp

theorem two_P_le_b {k : ℕ} (hk : 2 ≤ k) : 2 * P k ≤ b k := by
  by_cases he : k = 2
  · subst k
    norm_num [P, Profile.size, tail, List.ofFn_succ]
  · have h := P_square_le_b (r := k) (by omega)
    have hp := P_pos k
    nlinarith

theorem H_le_b_square {k : ℕ} (hk : 2 ≤ k) : H k ≤ b k ^ 2 := by
  rw [H_eq_P_mul (by omega)]
  have hb := twenty_le_b hk
  have h := two_P_le_b hk
  have hm := Nat.mul_le_mul_right (b k) h
  nlinarith

/-- First bound in (9): b_k ≤ T_(k+2)^(1/3). -/
theorem b_cube_le_tower {k : ℕ} (hk : 2 ≤ k) : b k ^ 3 ≤ tower (k + 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [tower_succ, tower_zero]
  | succ k hk ih =>
    have hg := b_le_pow_square (r := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hg
    have hb := twenty_le_b hk
    have hm := Nat.mul_le_mul_right (b k ^ 2) (show 3 ≤ b k by omega)
    have he : b k ^ 2 * 3 ≤ tower (k + 2) := by nlinarith
    calc
      b (k + 1) ^ 3 ≤ (2 ^ (b k ^ 2)) ^ 3 := Nat.pow_le_pow_left hg _
      _ = 2 ^ (b k ^ 2 * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ tower (k + 2) := Nat.pow_le_pow_right (by decide) he
      _ = tower (k + 1 + 2) := by rfl

/-- Second bound in (9): H_k ≤ T_(k+2)^(2/3). -/
theorem H_cube_le_tower_square {k : ℕ} (hk : 2 ≤ k) : H k ^ 3 ≤ tower (k + 2) ^ 2 := by
  calc
    H k ^ 3 ≤ (b k ^ 2) ^ 3 := Nat.pow_le_pow_left (H_le_b_square hk) _
    _ = (b k ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (b_cube_le_tower hk) _

theorem four_succ_le_pow {n : ℕ} (hn : 5 ≤ n) : 4 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- A certified binary length, with room for the final witness exponent. -/
theorem binary_length_bound {n : ℕ} (hn : 20 ≤ n) : 4 * (Nat.log 2 n + 1) ≤ n := by
  by_cases hl : 5 ≤ Nat.log 2 n
  · exact (four_succ_le_pow hl).trans (Nat.pow_log_le_self 2 (by omega))
  · omega

/-- Third bound in (9): F_k ≤ T_(k+3)^(1/2). -/
theorem F_square_le_tower {k : ℕ} (hk : 2 ≤ k) : F k ^ 2 ≤ tower (k + 3) := by
  let L := Nat.log 2 (b k) + 1
  have hb : b k ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) (b k)).le
  have hL : 4 * L ≤ b k := binary_length_bound (twenty_le_b hk)
  have hH := H_le_b_square hk
  have hpow : H k ≤ 2 ^ (2 * L) := by
    calc
      H k ≤ b k ^ 2 := hH
      _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hb _
      _ = _ := by rw [← pow_mul, Nat.mul_comm L 2]
  have he : (2 * L) * (H k * 2) ≤ tower (k + 2) := by
    have h1 := Nat.mul_le_mul_left (4 * L) hH
    have h2 := Nat.mul_le_mul_right (b k ^ 2) hL
    have h3 := b_cube_le_tower hk
    nlinarith
  calc
    F k ^ 2 = H k ^ (H k * 2) := by rw [F, ← pow_mul]
    _ ≤ (2 ^ (2 * L)) ^ (H k * 2) := Nat.pow_le_pow_left hpow _
    _ = 2 ^ ((2 * L) * (H k * 2)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ tower (k + 2) := Nat.pow_le_pow_right (by decide) he
    _ = tower (k + 3) := rfl

end GeneralizedKServer.UpperBound.SupportRecurrence

module

public import UpperBound.RefinedTower
public import UpperBound.RefinedParameters

/-! # The explicit deterministic competitive factor has height k+4

All exponential estimates are integer inequalities; no numerical approximation,
real logarithm, or unproved analytic growth estimate enters the proof.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace SupportRecurrence

theorem H_lower {k : ℕ} (hk : 2 ≤ k) : 21 * (k + 1) ≤ H k := by
  have hprod := Finset.mul_le_prod
    (f := fun s => k.choose s * b s + 1)
    (s := Finset.Ico 1 (k + 1)) (fun _ _ => Nat.succ_le_succ (Nat.zero_le _))
    (show 1 ∈ Finset.Ico 1 (k + 1) by simp; omega)
    (show 2 ∈ Finset.Ico 1 (k + 1) by simp; omega) (by decide : (1 : ℕ) ≠ 2)
  have hchoose : 1 ≤ k.choose 2 := Nat.choose_pos hk
  rw [← H_eq_prod] at hprod
  simp only [Nat.choose_one_right, b_one, b_two, mul_one] at hprod
  nlinarith

theorem hundred_mul_le_F {k : ℕ} (hk : 2 ≤ k) : 100 * k ≤ F k := by
  have hH := H_lower hk
  have hH2 : 2 ≤ H k := by omega
  have hpow : H k ^ 2 ≤ F k := Nat.pow_le_pow_right (H_pos k) hH2
  nlinarith

end SupportRecurrence
namespace RefinedParameters
open TowerLowerBound (tower)

/-- The integer version of log_2 fnew(k) ≤ 100 F_k k. -/
theorem factor_le_pow_linear {k : ℕ} (hk : 2 ≤ k) :
    fnew k ≤ 2 ^ (100 * SupportRecurrence.F k * k) := by
  let F := SupportRecurrence.F k
  have hF100 : 100 * k ≤ F := SupportRecurrence.hundred_mul_le_F hk
  have hF : 16 ≤ F := by omega
  have hFp : F ≤ 2 ^ F := (Nat.lt_pow_self (by decide)).le
  have hkp : k ≤ 2 ^ k := (Nat.lt_pow_self (by decide)).le
  have hq : q k ≤ 8 * F * k := by unfold q; dsimp [F] at *; nlinarith
  have hqp : q k ≤ 2 ^ (3 + F + k) := by
    calc
      q k ≤ 8 * F * k := hq
      _ ≤ 2 ^ 3 * 2 ^ F * 2 ^ k := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hFp) hkp
      _ = _ := by rw [pow_add, pow_add]
  have hbase : 1 + 2 * F ≤ 2 ^ (2 + F) := by
    have hm := Nat.mul_le_mul_left 4 hFp
    rw [pow_add]; norm_num; omega
  let E := 1 + F + (3 + F + k) + (2 + F) * k
  have hm : m k ≤ 2 ^ E := by
    rw [m, G_standard (by omega : 0 < k)]
    calc
      2 * SupportRecurrence.F k * q k * (1 + 2 * SupportRecurrence.F k) ^ k ≤
          2 * 2 ^ F * 2 ^ (3 + F + k) * (2 ^ (2 + F)) ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hFp) hqp)
          (Nat.pow_le_pow_left hbase _)
      _ = 2 ^ E := by
        rw [← pow_mul]
        change 2 ^ 1 * 2 ^ F * 2 ^ (3 + F + k) * 2 ^ ((2 + F) * k) = _
        rw [← pow_add, ← pow_add, ← pow_add]
  have hfactor : fnew k ≤ 2 ^ (28 + 12 * q k + 4 * k + 3 * E) := by
    unfold fnew factor M
    calc
      _ ≤ 2 ^ 28 * (4 ^ q k) ^ 6 * (2 ^ k) ^ 2 * 4 ^ k * (2 ^ E) ^ 3 := by
        gcongr
        · norm_num
      _ = 2 ^ (28 + 12 * q k + 4 * k + 3 * E) := by
        have hfour : (4 : ℕ) = 2 ^ 2 := rfl
        rw [hfour]
        simp only [← pow_mul, ← pow_add]
        congr 1
        dsimp [E]
        ring
  have he : 28 + 12 * q k + 4 * k + 3 * E ≤ 100 * F * k := by
    have hqeq : q k = 6 * F * k + 1 := rfl
    dsimp [E]
    rw [hqeq]
    nlinarith [Nat.mul_le_mul_left k hF, Nat.mul_le_mul_left F hk]
  exact hfactor.trans (Nat.pow_le_pow_right (by decide) he)

theorem factor_le_pow_square {k : ℕ} (hk : 2 ≤ k) :
    fnew k ≤ 2 ^ (SupportRecurrence.F k ^ 2) := by
  apply (factor_le_pow_linear hk).trans
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_right (SupportRecurrence.F k) (SupportRecurrence.hundred_mul_le_F hk)
  nlinarith

/-- The claimed deterministic tower height, with the exact shared tower convention. -/
theorem factor_le_tower {k : ℕ} (hk : 2 ≤ k) : fnew k ≤ tower (k + 4) :=
  (factor_le_pow_square hk).trans
    (Nat.pow_le_pow_right (by decide) (SupportRecurrence.F_square_le_tower hk))

end RefinedParameters
end GeneralizedKServer.UpperBound

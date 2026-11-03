module

public import UpperBound.PhysicalConversion

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Reusable parameters for both physical conversion passes -/

noncomputable section
namespace GeneralizedKServer.UpperBound

structure SelectionParameters (k D : ℕ) where
  m : ℕ
  theta : ℝ
  gamma : ℝ
  m_pos : 0 < m
  theta_pos : 0 < theta
  category : CategoryBound k D gamma
  small : (Constants.F k D : ℝ) * (D * theta) +
    (2 * Constants.F k D - 2 : ℝ) * Reference.eta m * gamma < 1

namespace SelectionParameters
variable {k D : ℕ}
def M (P : SelectionParameters k D) : ℕ := TrackerWeights.M P.theta
def C_U (P : SelectionParameters k D) : ℝ := (64 / 3 : ℝ) * k * 2 ^ k * (P.m : ℝ) ^ 2
def C_R (P : SelectionParameters k D) : ℝ := 2 ^ (k + 3) * k * P.m
def C_B (P : SelectionParameters k D) : ℝ := 400 * (P.M : ℝ) ^ 3 * P.C_U
def C_L (P : SelectionParameters k D) : ℝ := 400 * (P.M : ℝ) ^ 3 * P.C_R
def C_H (P : SelectionParameters k D) : ℝ := P.C_L * P.C_B
def factor (P : SelectionParameters k D) : ℕ := 163840000 * P.M ^ 6 * k ^ 2 * 4 ^ k * P.m ^ 3

theorem one_le_C_R (P : SelectionParameters k D) (hk : 0 < k) : 1 ≤ P.C_R := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.m_pos
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk') hm

theorem one_le_C_U (P : SelectionParameters k D) (hk : 0 < k) : 1 ≤ P.C_U := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ P.m := by exact_mod_cast P.m_pos
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hh := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hk' hp) (one_le_pow₀ hm (n := 2))
  unfold C_U
  nlinarith

theorem one_le_C_H (P : SelectionParameters k D) (hk : 0 < k) : 1 ≤ P.C_H := by
  have hM : (1 : ℝ) ≤ P.M := by exact_mod_cast TrackerWeights.M_pos P.theta
  have hpre : (1 : ℝ) ≤ 400 * (P.M : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hpre (P.one_le_C_R hk))
    (one_le_mul_of_one_le_of_one_le hpre (P.one_le_C_U hk))

theorem six_C_H (P : SelectionParameters k D) : 6 * P.C_H = (P.factor : ℝ) := by
  unfold C_H C_L C_B C_R C_U factor
  push_cast
  have hp : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using! mul_pow (2 : ℝ) 2 k
  rw [pow_add, hp]
  ring

end SelectionParameters
end GeneralizedKServer.UpperBound

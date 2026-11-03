module

public import UpperBound.Checkpoint5

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Constants for the two physical conversion passes -/

namespace GeneralizedKServer.UpperBound
namespace TransferConstants

theorem auxiliary_bound {P L V Z A : ℝ}
    (hZ : Z ≤ 18 * P * (L + V)) (hA : A ≤ 8 * Z + (16 * P - 8) * V) :
    A ≤ 144 * P * L + (160 * P - 8) * V := by linarith

theorem physical_bound {P L V A C cost : ℝ} (hP : 1 ≤ P) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hC : 1 ≤ C) (htrack : V ≤ P * L) (hA : A ≤ 144 * P * L + (160 * P - 8) * V)
    (hcost : cost ≤ (P - 1) * C * A + (16 * (P - 1) ^ 2 + 1) * V) :
    cost ≤ 400 * P ^ 3 * C * L := by
  have hP0 : 0 ≤ P := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hN : 0 ≤ P - 1 := by linarith
  have hA' : A ≤ 320 * P ^ 2 * L := by
    have hv := mul_le_mul_of_nonneg_left htrack (show 0 ≤ 160 * P - 8 by linarith)
    have hp := mul_nonneg (show 0 ≤ P - 1 by linarith) (mul_nonneg hP0 hL)
    nlinarith
  have hcost' : cost ≤ (P - 1) * C * (320 * P ^ 2 * L) + (16 * (P - 1) ^ 2 + 1) * (P * L) :=
    hcost.trans (add_le_add (mul_le_mul_of_nonneg_left hA' (mul_nonneg hN hC0))
      (mul_le_mul_of_nonneg_left htrack (by positivity)))
  have h₁ : (P - 1) * C * (320 * P ^ 2 * L) ≤ 320 * P ^ 3 * C * L := by
    have hh := mul_le_mul_of_nonneg_right (show P - 1 ≤ P by linarith)
      (show 0 ≤ C * (320 * P ^ 2 * L) by positivity)
    nlinarith
  have h₂ : (16 * (P - 1) ^ 2 + 1) * (P * L) ≤ 17 * P ^ 3 * L := by
    have hh : 16 * (P - 1) ^ 2 + 1 ≤ 17 * P ^ 2 := by nlinarith
    have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg hP0 hL)
    nlinarith
  have h₃ : 17 * P ^ 3 * L ≤ 17 * P ^ 3 * C * L := by
    have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ 17 * P ^ 3 * L by positivity)
    nlinarith
  have h₄ : 0 ≤ P ^ 3 * C * L := by positivity
  linarith

end TransferConstants
namespace Constants

noncomputable def C_B (k D : ℕ) : ℝ := 400 * (M k D : ℝ) ^ 3 * C_U k D
noncomputable def C_L (k D : ℕ) : ℝ := 400 * (M k D : ℝ) ^ 3 * C_R k D

theorem C_L_mul_C_B (k D : ℕ) : C_L k D * C_B k D = C_H k D := by
  unfold C_L C_B C_H
  ring

theorem one_le_C_R {k : ℕ} (hk : 0 < k) (D : ℕ) : 1 ≤ C_R k D := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ m k D := by exact_mod_cast m_pos k D
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := one_le_pow₀ (by norm_num)
  unfold C_R
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hk') hm

theorem one_le_C_U {k : ℕ} (hk : 0 < k) (D : ℕ) : 1 ≤ C_U k D := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ m k D := by exact_mod_cast m_pos k D
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  unfold C_U
  have hkm : (1 : ℝ) ≤ k * 2 ^ k := one_le_mul_of_one_le_of_one_le hk' hp
  have hsq : (1 : ℝ) ≤ (m k D : ℝ) ^ 2 := one_le_pow₀ hm
  have hh := one_le_mul_of_one_le_of_one_le hkm hsq
  nlinarith

theorem one_le_C_H {k : ℕ} (hk : 0 < k) (D : ℕ) : 1 ≤ C_H k D := by
  have hM : (1 : ℝ) ≤ M k D := by exact_mod_cast M_pos k D
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)) (one_le_C_U hk D))
    (one_le_C_R hk D)

end Constants
end GeneralizedKServer.UpperBound

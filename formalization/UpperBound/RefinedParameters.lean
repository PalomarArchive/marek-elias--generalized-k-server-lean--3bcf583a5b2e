module

public import UpperBound.BalancedValue
public import UpperBound.RefinedSelector
public import UpperBound.SelectionParameters

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Self-contained parameters (GI1)--(GI9)

The support-wise finiteness constant is used in every parameter. These are
the exact expressions in equations (11)--(12) of the refinement manuscript.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound.RefinedParameters

def G (k : ℕ) : ℕ := BalancedProduct.bound k (k * SupportRecurrence.F k)
def q (k : ℕ) : ℕ := 6 * SupportRecurrence.F k * k + 1
def theta (k : ℕ) : ℝ := 6 / q k
def epsilon (k : ℕ) : ℝ := k * theta k
def m (k : ℕ) : ℕ := 2 * SupportRecurrence.F k * q k * G k
def M (k : ℕ) : ℕ := 4 ^ q k
def factor (k : ℕ) : ℕ := 163840000 * M k ^ 6 * k ^ 2 * 4 ^ k * m k ^ 3
def fnew (k : ℕ) : ℕ := factor k

theorem G_pos (k : ℕ) : 0 < G k := BalancedProduct.bound_pos _ _
theorem q_pos (k : ℕ) : 0 < q k := Nat.succ_pos _
theorem m_pos (k : ℕ) : 0 < m k := by
  unfold m
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (SupportRecurrence.F_pos k)) (q_pos k)) (G_pos k)
theorem theta_pos (k : ℕ) : 0 < theta k := by
  have hq : (0 : ℝ) < q k := by exact_mod_cast q_pos k
  unfold theta
  positivity

theorem category {k : ℕ} (hk : 0 < k) : CategoryBound k k (G k) (SupportRecurrence.F k) :=
  BalancedProduct.product_le hk (k * SupportRecurrence.F k)

theorem G_standard {k : ℕ} (hk : 0 < k) : G k = (1 + 2 * SupportRecurrence.F k) ^ k := by
  simp [G, BalancedProduct.bound, hk.ne']

theorem fnew_formula {k : ℕ} (hk : 0 < k) :
    fnew k = 163840000 * (4 ^ (6 * SupportRecurrence.F k * k + 1)) ^ 6 * k ^ 2 * 4 ^ k *
      (2 * SupportRecurrence.F k * (6 * SupportRecurrence.F k * k + 1) * (1 + 2 * SupportRecurrence.F k) ^ k) ^ 3 := by
  simp only [fnew, factor, M, m, q, G_standard hk]

theorem tracker_exponent (k : ℕ) : TrackerWeights.q (theta k) = q k := by
  have hq : (q k : ℝ) ≠ 0 := by exact_mod_cast (q_pos k).ne'
  have he : 6 / theta k = (q k : ℝ) := by unfold theta; field_simp
  rw [TrackerWeights.q, he, Nat.ceil_natCast]

theorem pool_size (k : ℕ) : TrackerWeights.M (theta k) = M k := by
  rw [TrackerWeights.M, tracker_exponent]
  rfl

theorem service_error_lt_one (k : ℕ) : epsilon k < 1 := by
  have hF : (1 : ℝ) ≤ SupportRecurrence.F k := by exact_mod_cast SupportRecurrence.F_pos k
  have hD : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq : (0 : ℝ) < q k := by exact_mod_cast q_pos k
  have he : (q k : ℝ) = 6 * SupportRecurrence.F k * k + 1 := by simp [q]
  have hm := mul_le_mul_of_nonneg_right hF hD
  unfold epsilon theta
  rw [← mul_div_assoc, div_lt_iff₀ hq]
  nlinarith

theorem selector_budget (k : ℕ) :
    (SupportRecurrence.F k : ℝ) * epsilon k +
      (2 * SupportRecurrence.F k - 2 : ℝ) * Reference.eta (m k) * G k =
        1 - 1 / ((SupportRecurrence.F k : ℝ) * q k) := by
  have hF : (SupportRecurrence.F k : ℝ) ≠ 0 := by exact_mod_cast (SupportRecurrence.F_pos k).ne'
  have hq : (q k : ℝ) ≠ 0 := by exact_mod_cast (q_pos k).ne'
  have hG : (G k : ℝ) ≠ 0 := by exact_mod_cast (G_pos k).ne'
  unfold epsilon theta Reference.eta m
  push_cast
  field_simp
  simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem selector_small (k : ℕ) :
    (SupportRecurrence.F k : ℝ) * epsilon k +
      (2 * SupportRecurrence.F k - 2 : ℝ) * Reference.eta (m k) * G k < 1 := by
  rw [selector_budget]
  have hF : (0 : ℝ) < SupportRecurrence.F k := by exact_mod_cast SupportRecurrence.F_pos k
  have hq : (0 : ℝ) < q k := by exact_mod_cast q_pos k
  have hh : 0 < 1 / ((SupportRecurrence.F k : ℝ) * q k) := by positivity
  linarith

def C_U (k : ℕ) : ℝ := (64 / 3 : ℝ) * k * 2 ^ k * (m k : ℝ) ^ 2
def C_R (k : ℕ) : ℝ := 2 ^ (k + 3) * k * m k
def C_B (k : ℕ) : ℝ := 400 * (M k : ℝ) ^ 3 * C_U k
def C_L (k : ℕ) : ℝ := 400 * (M k : ℝ) ^ 3 * C_R k
def C_H (k : ℕ) : ℝ := C_L k * C_B k

theorem one_le_C_R {k : ℕ} (hk : 0 < k) : 1 ≤ C_R k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ m k := by exact_mod_cast m_pos k
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk') hm

theorem one_le_C_U {k : ℕ} (hk : 0 < k) : 1 ≤ C_U k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (1 : ℝ) ≤ m k := by exact_mod_cast m_pos k
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hh := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hk' hp) (one_le_pow₀ hm (n := 2))
  unfold C_U
  nlinarith

theorem C_L_nonneg (k : ℕ) : 0 ≤ C_L k := by unfold C_L C_R; positivity

theorem C_H_nonneg (k : ℕ) : 0 ≤ C_H k := by unfold C_H C_L C_B C_U C_R; positivity

theorem six_C_H (k : ℕ) : 6 * C_H k = (factor k : ℝ) := by
  unfold C_H C_L C_B C_R C_U factor
  push_cast
  have hp : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using! mul_pow (2 : ℝ) 2 k
  rw [pow_add, hp]
  ring

theorem C_H_le_factor (k : ℕ) : C_H k ≤ (factor k : ℝ) := by
  rw [← six_C_H]
  nlinarith [C_H_nonneg k]

end GeneralizedKServer.UpperBound.RefinedParameters

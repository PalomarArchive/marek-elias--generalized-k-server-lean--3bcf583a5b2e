module

public import UpperBound.BalancedValue
public import UpperBound.SelectionParameters

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Self-contained parameters (GI1)--(GI9)

The geometric finiteness constant is unchanged. Only the retained category
count, grid, service allowance, and posterior-tracker threshold are refined.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound.BalancedParameters

def G (k D : ℕ) : ℕ := BalancedProduct.bound k (D * Constants.F k D)
def q (k D : ℕ) : ℕ := 6 * Constants.F k D * D + 1
def theta (k D : ℕ) : ℝ := 6 / q k D
def epsilon (k D : ℕ) : ℝ := D * theta k D
def m (k D : ℕ) : ℕ := 2 * Constants.F k D * q k D * G k D
def M (k D : ℕ) : ℕ := 4 ^ q k D
def factor (k D : ℕ) : ℕ := 163840000 * M k D ^ 6 * k ^ 2 * 4 ^ k * m k D ^ 3
def fsc (k : ℕ) : ℕ := factor k k

theorem G_pos (k D : ℕ) : 0 < G k D := BalancedProduct.bound_pos _ _
theorem q_pos (k D : ℕ) : 0 < q k D := Nat.succ_pos _
theorem m_pos (k D : ℕ) : 0 < m k D := by
  unfold m
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Constants.F_pos k D)) (q_pos k D)) (G_pos k D)
theorem theta_pos (k D : ℕ) : 0 < theta k D := by
  have hq : (0 : ℝ) < q k D := by exact_mod_cast q_pos k D
  unfold theta
  positivity

theorem category {k : ℕ} (hk : 0 < k) (D : ℕ) : CategoryBound k D (G k D) :=
  BalancedProduct.product_le hk (D * Constants.F k D)

theorem G_standard {k : ℕ} (hk : 0 < k) : G k k = (1 + 2 * Constants.F k k) ^ k := by
  simp [G, BalancedProduct.bound, hk.ne']

theorem fsc_formula {k : ℕ} (hk : 0 < k) :
    fsc k = 163840000 * (4 ^ (6 * Constants.F k k * k + 1)) ^ 6 * k ^ 2 * 4 ^ k *
      (2 * Constants.F k k * (6 * Constants.F k k * k + 1) * (1 + 2 * Constants.F k k) ^ k) ^ 3 := by
  simp only [fsc, factor, M, m, q, G_standard hk]

theorem tracker_exponent (k D : ℕ) : TrackerWeights.q (theta k D) = q k D := by
  have hq : (q k D : ℝ) ≠ 0 := by exact_mod_cast (q_pos k D).ne'
  have he : 6 / theta k D = (q k D : ℝ) := by unfold theta; field_simp
  rw [TrackerWeights.q, he, Nat.ceil_natCast]

theorem pool_size (k D : ℕ) : TrackerWeights.M (theta k D) = M k D := by
  rw [TrackerWeights.M, tracker_exponent]
  rfl

theorem service_error_lt_one (k D : ℕ) : epsilon k D < 1 := by
  have hF : (1 : ℝ) ≤ Constants.F k D := by exact_mod_cast Constants.F_pos k D
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hq : (0 : ℝ) < q k D := by exact_mod_cast q_pos k D
  have he : (q k D : ℝ) = 6 * Constants.F k D * D + 1 := by simp [q]
  have hm := mul_le_mul_of_nonneg_right hF hD
  unfold epsilon theta
  rw [← mul_div_assoc, div_lt_iff₀ hq]
  nlinarith

theorem selector_budget (k D : ℕ) :
    (Constants.F k D : ℝ) * epsilon k D +
      (2 * Constants.F k D - 2 : ℝ) * Reference.eta (m k D) * G k D =
        1 - 1 / ((Constants.F k D : ℝ) * q k D) := by
  have hF : (Constants.F k D : ℝ) ≠ 0 := by exact_mod_cast (Constants.F_pos k D).ne'
  have hq : (q k D : ℝ) ≠ 0 := by exact_mod_cast (q_pos k D).ne'
  have hG : (G k D : ℝ) ≠ 0 := by exact_mod_cast (G_pos k D).ne'
  unfold epsilon theta Reference.eta m
  push_cast
  field_simp
  simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem selector_small (k D : ℕ) :
    (Constants.F k D : ℝ) * epsilon k D +
      (2 * Constants.F k D - 2 : ℝ) * Reference.eta (m k D) * G k D < 1 := by
  rw [selector_budget]
  have hF : (0 : ℝ) < Constants.F k D := by exact_mod_cast Constants.F_pos k D
  have hq : (0 : ℝ) < q k D := by exact_mod_cast q_pos k D
  have hh : 0 < 1 / ((Constants.F k D : ℝ) * q k D) := by positivity
  linarith

def parameters {k : ℕ} (hk : 0 < k) (D : ℕ) : SelectionParameters k D where
  m := m k D
  theta := theta k D
  gamma := G k D
  m_pos := m_pos k D
  theta_pos := theta_pos k D
  category := category hk D
  small := selector_small k D

theorem parameters_factor {k : ℕ} (hk : 0 < k) (D : ℕ) : (parameters hk D).factor = factor k D := by
  simp only [SelectionParameters.factor, SelectionParameters.M, parameters, pool_size, factor]

end GeneralizedKServer.UpperBound.BalancedParameters

module

public import UpperBound.TrackerWeights

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The dimension-free convolution bound four (NI7) -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.TrackerWeights

theorem alpha_le_sqrt (n : ℕ) : alpha n ≤ 1 / Real.sqrt (n + 1) := by
  have hden : (n + 1 : ℝ) ≤ (denom n : ℝ) ^ 2 := by
    exact_mod_cast (denom_minimal n (denom n)).mp le_rfl
  have hd0 : (0 : ℝ) ≤ denom n := by positivity
  have hd : Real.sqrt (n + 1) ≤ denom n := (Real.sqrt_le_iff).mpr ⟨hd0, hden⟩
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hd

theorem reciprocal_sqrt_step (n : ℕ) :
    1 / Real.sqrt (n + 1) ≤ 2 * (Real.sqrt (n + 1) - Real.sqrt n) := by
  have h0 : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_iff₀ h0).mpr
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  nlinarith [sq_nonneg (Real.sqrt (n + 1) - Real.sqrt n)]

theorem sum_reciprocal_sqrt (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / Real.sqrt (j + 1)) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [reciprocal_sqrt_step n]

private theorem half_bound (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ Finset.range ((m + 1) / 2), alpha j * alpha (m - 1 - j)) ≤ 2 := by
  let h := (m + 1) / 2
  have hh : 0 < h := by dsimp [h]; omega
  have hhalf : ∀ j < h, h ≤ m - j := by intro j hj; dsimp [h] at *; omega
  have hb (j : ℕ) (hj : j < h) :
      alpha j * alpha (m - 1 - j) ≤ (1 / Real.sqrt (j + 1)) * (1 / Real.sqrt h) := by
    have hjm : j < m := by dsimp [h] at hj; omega
    have he : m - 1 - j + 1 = m - j := by omega
    have ht : alpha (m - 1 - j) ≤ 1 / Real.sqrt h := by
      calc
        _ ≤ 1 / Real.sqrt (m - 1 - j + 1 : ℕ) := by simpa only [Nat.cast_add, Nat.cast_one] using! alpha_le_sqrt (m - 1 - j)
        _ = 1 / Real.sqrt (m - j : ℕ) := by rw [he]
        _ ≤ _ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hh))
          (Real.sqrt_le_sqrt (by exact_mod_cast hhalf j hj))
    exact mul_le_mul (alpha_le_sqrt j) ht (alpha_pos _).le (by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range h, (1 / Real.sqrt (j + 1)) * (1 / Real.sqrt h) :=
      Finset.sum_le_sum (fun j hj => hb j (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range h, 1 / Real.sqrt (j + 1)) * (1 / Real.sqrt h) := by rw [Finset.sum_mul]
    _ ≤ (2 * Real.sqrt h) * (1 / Real.sqrt h) :=
      mul_le_mul_of_nonneg_right (sum_reciprocal_sqrt h) (by positivity)
    _ = 2 := by
      have : Real.sqrt h ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hh))
      field_simp

/-- Reflection of the first half covers every index; the middle term may be
counted twice, and all terms are nonnegative. -/
theorem convolution_le_four (m : ℕ) :
    (∑ j ∈ Finset.range m, alpha j * alpha (m - 1 - j)) ≤ 4 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm0 : 0 < m := by omega
  let h := (m + 1) / 2
  let f : ℕ → ℝ := fun j => alpha j * alpha (m - 1 - j)
  let g : ℕ → ℝ := fun j => if j < h then f j else 0
  have hp (j : ℕ) (hj : j < m) : f j ≤ g j + g (m - 1 - j) := by
    have hr : m - 1 - (m - 1 - j) = j := by omega
    have hf : f (m - 1 - j) = f j := by simp only [f, hr, mul_comm]
    have hn : 0 ≤ f j := mul_nonneg (alpha_pos _).le (alpha_pos _).le
    have hcases : j < h ∨ m - 1 - j < h := by dsimp [h]; omega
    rcases hcases with hjh | hrh
    · by_cases hrev : m - 1 - j < h <;> simp [g, hjh, hrev, hf, hn]
    · by_cases hjh : j < h <;> simp [g, hjh, hrh, hf, hn]
  have hsum : (∑ j ∈ Finset.range m, g j) = ∑ j ∈ Finset.range h, f j := by
    rw [show Finset.range h = (Finset.range m).filter (fun j => j < h) from by
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; dsimp [h]; omega]
    rw [Finset.sum_filter]
  have hs := Finset.sum_le_sum (fun j hj => hp j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, hsum] at hs
  have hh := half_bound m hm0
  change (∑ j ∈ Finset.range h, f j) ≤ 2 at hh
  change (∑ j ∈ Finset.range m, f j) ≤ 4
  linarith

end GeneralizedKServer.UpperBound.TrackerWeights

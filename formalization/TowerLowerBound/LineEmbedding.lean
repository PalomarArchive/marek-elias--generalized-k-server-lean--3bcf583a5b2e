module

public import TowerLowerBound.ComparisonMap
public import TowerLowerBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Zero-based hierarchical binary embeddings in the real line. -/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

def bitValue (b : Bool) : ℝ := if b then 1 else 0

def digitCode {n : ℕ} (L : ℝ) (x : Bits n) : ℝ := ∑ t, bitValue (x t) * L ^ t.val

def lowCode {n : ℕ} (L : ℝ) (x : Bits n) (s : Fin n) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < s), bitValue (x t) * L ^ t.val

def digitEmbed {n : ℕ} (L δ : ℝ) (x : Bits n) : ℝ := δ * digitCode L x

def digitWidth (L : ℝ) (n : ℕ) : ℝ := ∑ t : Fin n, L ^ t.val

theorem low_weight_sum {n : ℕ} (L : ℝ) (s : Fin n) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < s), L ^ t.val) =
      ∑ t ∈ Finset.range s.val, L ^ t := by
  apply Finset.sum_bij (fun t _ => t.val)
  · intro t ht
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  · intro t _ u _ h; exact Fin.ext h
  · intro t ht
    have hs : t < s.val := Finset.mem_range.mp ht
    exact ⟨⟨t, hs.trans s.isLt⟩, by simp [show (⟨t, hs.trans s.isLt⟩ : Fin n) < s from hs], rfl⟩
  · intro t _; rfl

theorem lowCode_bounds {n : ℕ} (L : ℝ) (hL : 0 ≤ L) (x : Bits n) (s : Fin n) :
    0 ≤ lowCode L x s ∧ lowCode L x s ≤ ∑ t ∈ Finset.range s.val, L ^ t := by
  constructor
  · exact Finset.sum_nonneg (fun t _ => mul_nonneg (by cases x t <;> simp [bitValue]) (pow_nonneg hL _))
  · rw [← low_weight_sum L s]
    apply Finset.sum_le_sum
    intro t _
    cases x t <;> simp [bitValue, pow_nonneg hL]

theorem digitCode_bounds {n : ℕ} (L : ℝ) (hL : 0 ≤ L) (x : Bits n) :
    0 ≤ digitCode L x ∧ digitCode L x ≤ digitWidth L n := by
  constructor
  · exact Finset.sum_nonneg (fun t _ => mul_nonneg (by cases x t <;> simp [bitValue]) (pow_nonneg hL _))
  · apply Finset.sum_le_sum
    intro t _
    cases x t <;> simp [bitValue, pow_nonneg hL]

theorem digitCode_difference {n : ℕ} (L : ℝ) (x y : Bits n) (s : Fin n)
    (higher : ∀ t, s < t → x t = y t) :
    digitCode L x - digitCode L y = lowCode L x s - lowCode L y s +
      (bitValue (x s) - bitValue (y s)) * L ^ s.val := by
  have term : ∀ t : Fin n,
      (bitValue (x t) - bitValue (y t)) * L ^ t.val =
        (if t < s then (bitValue (x t) - bitValue (y t)) * L ^ t.val else 0) +
        (if t = s then (bitValue (x s) - bitValue (y s)) * L ^ s.val else 0) := by
    intro t
    rcases lt_trichotomy t s with ht | ht | ht
    · simp [ht, ne_of_lt ht]
    · subst t; simp
    · simp [not_lt_of_ge ht.le, ne_of_gt ht, higher t ht]
  calc
    digitCode L x - digitCode L y = ∑ t : Fin n,
        (bitValue (x t) - bitValue (y t)) * L ^ t.val := by
      simp [digitCode, Finset.sum_sub_distrib, sub_mul]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun t _ => term t), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      congr 1
      simp only [lowCode, ← Finset.sum_sub_distrib, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t < s <;> simp [ht, sub_mul]

theorem geometric_sum_eq (L : ℝ) (hL : 1 < L) (s : ℕ) :
    (∑ t ∈ Finset.range s, L ^ t) = (L ^ s - 1) / (L - 1) := by
  apply (eq_div_iff (by linarith : L - 1 ≠ 0)).mpr
  exact geom_sum_mul L s

theorem digitCode_distance_bounds {n : ℕ} (L : ℝ) (hL : 3 ≤ L)
    (x y : Bits n) (s : Fin n) (hs : x s ≠ y s)
    (higher : ∀ t, s < t → x t = y t) :
    L ^ s.val * (L - 2) / (L - 1) ≤ |digitCode L x - digitCode L y| ∧
    |digitCode L x - digitCode L y| ≤ L ^ s.val * L / (L - 1) := by
  have hl : 0 ≤ L := by linarith
  have hp : 0 < L - 1 := by linarith
  have hw : 0 ≤ L ^ s.val := pow_nonneg hl _
  have hx := lowCode_bounds L hl x s
  have hy := lowCode_bounds L hl y s
  have heq := digitCode_difference L x y s higher
  have hb : L ^ s.val - (∑ t ∈ Finset.range s.val, L ^ t) ≤ |digitCode L x - digitCode L y| ∧
      |digitCode L x - digitCode L y| ≤ L ^ s.val + ∑ t ∈ Finset.range s.val, L ^ t := by
    have ha := le_abs_self (digitCode L x - digitCode L y)
    have hn := neg_le_abs (digitCode L x - digitCode L y)
    constructor
    · cases hxs : x s <;> cases hys : y s
      all_goals simp only [hxs, hys, bitValue, Bool.false_eq_true, if_false, if_true] at hs heq
      all_goals norm_num at hs
      all_goals norm_num at heq
      all_goals linarith
    · apply abs_le.mpr
      cases hxs : x s <;> cases hys : y s
      all_goals simp only [hxs, hys, bitValue, Bool.false_eq_true, if_false, if_true] at hs heq
      all_goals norm_num at hs
      all_goals norm_num at heq
      all_goals constructor <;> linarith
  rw [geometric_sum_eq L (by linarith)] at hb
  constructor
  · apply le_trans _ hb.1
    apply (div_le_iff₀ hp).mpr
    have := (div_mul_cancel₀ (L ^ s.val - 1) (ne_of_gt hp))
    nlinarith
  · apply le_trans hb.2
    apply (le_div_iff₀ hp).mpr
    have := (div_mul_cancel₀ (L ^ s.val - 1) (ne_of_gt hp))
    nlinarith

theorem embed_distance_bounds {n : ℕ} (L δ : ℝ) (hL : 3 ≤ L) (hδ : 0 < δ)
    (x y : Bits n) (hxy : x ≠ y) :
    let s := topDiff x y hxy
    δ * L ^ s.val * (L - 2) / (L - 1) ≤ |digitEmbed L δ x - digitEmbed L δ y| ∧
    |digitEmbed L δ x - digitEmbed L δ y| ≤ δ * L ^ s.val * L / (L - 1) := by
  have h := digitCode_distance_bounds L hL x y (topDiff x y hxy)
    (topDiff_ne x y hxy) (topDiff_above x y hxy)
  have heq : |digitEmbed L δ x - digitEmbed L δ y| = δ * |digitCode L x - digitCode L y| := by
    rw [digitEmbed, digitEmbed, ← mul_sub, abs_mul, abs_of_pos hδ]
  dsimp only
  rw [heq]
  constructor
  · convert mul_le_mul_of_nonneg_left h.1 hδ.le using 1; ring
  · convert mul_le_mul_of_nonneg_left h.2 hδ.le using 1; ring

theorem embed_fine_bound {n : ℕ} (L δ : ℝ) (hL : 3 ≤ L) (hδ : 0 < δ)
    (x y : Bits n) (s : Fin n) (agree : ∀ t, s ≤ t → x t = y t) :
    |digitEmbed L δ x - digitEmbed L δ y| ≤ δ * (L ^ s.val - 1) / (L - 1) ∧
    |digitEmbed L δ x - digitEmbed L δ y| < δ * L ^ s.val / (L - 1) := by
  have hp : 0 < L - 1 := by linarith
  have hx := lowCode_bounds L (by linarith) x s
  have hy := lowCode_bounds L (by linarith) y s
  have heq := digitCode_difference L x y s (fun t ht => agree t ht.le)
  rw [agree s le_rfl] at heq
  have ha : |digitCode L x - digitCode L y| ≤ ∑ t ∈ Finset.range s.val, L ^ t := by
    apply abs_le.mpr
    constructor <;> linarith
  have habs : |digitEmbed L δ x - digitEmbed L δ y| = δ * |digitCode L x - digitCode L y| := by
    rw [digitEmbed, digitEmbed, ← mul_sub, abs_mul, abs_of_pos hδ]
  rw [habs]
  have first := mul_le_mul_of_nonneg_left ha hδ.le
  rw [geometric_sum_eq L (by linarith)] at first
  constructor
  · convert first using 1; ring
  · have hh : δ * ((L ^ s.val - 1) / (L - 1)) < δ * L ^ s.val / (L - 1) := by
      apply (lt_div_iff₀ hp).mpr
      have := div_mul_cancel₀ (L ^ s.val - 1) (ne_of_gt hp)
      nlinarith
    exact first.trans_lt hh

theorem digitEmbed_injective {n : ℕ} (L δ : ℝ) (hL : 3 ≤ L) (hδ : 0 < δ) :
    Function.Injective (digitEmbed (n := n) L δ) := by
  intro x y heq
  by_contra hxy
  have lower := (embed_distance_bounds L δ hL hδ x y hxy).1
  have pos : 0 < δ * L ^ (topDiff x y hxy).val * (L - 2) / (L - 1) := by
    exact div_pos (mul_pos (mul_pos hδ (pow_pos (by linarith) _)) (by linarith)) (by linarith)
  rw [heq, sub_self, abs_zero] at lower
  linarith

@[simp] theorem digitEmbed_zero (n : ℕ) (L δ : ℝ) :
    digitEmbed L δ (fun _ : Fin n => false) = 0 := by simp [digitEmbed, digitCode, bitValue]

@[simp] theorem digitEmbed_one (n : ℕ) (L δ : ℝ) :
    digitEmbed L δ (fun _ : Fin n => true) = δ * digitWidth L n := by
  simp [digitEmbed, digitCode, bitValue, digitWidth]

theorem digitEmbed_bounds {n : ℕ} (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (x : Bits n) :
    0 ≤ digitEmbed L δ x ∧ digitEmbed L δ x ≤ δ * digitWidth L n := by
  exact ⟨mul_nonneg hδ (digitCode_bounds L hL x).1,
    mul_le_mul_of_nonneg_left (digitCode_bounds L hL x).2 hδ⟩

theorem digitEmbed_diameter {n : ℕ} (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (x y : Bits n) :
    |digitEmbed L δ x - digitEmbed L δ y| ≤ δ * digitWidth L n := by
  have hx := digitEmbed_bounds L δ hL hδ x
  have hy := digitEmbed_bounds L δ hL hδ y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem digitEmbed_diameter_attained (n : ℕ) (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    |digitEmbed L δ (fun _ : Fin n => true) - digitEmbed L δ (fun _ : Fin n => false)| =
      δ * digitWidth L n := by
  rw [digitEmbed_one, digitEmbed_zero, sub_zero]
  exact abs_of_nonneg (mul_nonneg hδ (Finset.sum_nonneg (fun t _ => pow_nonneg hL t.val)))

theorem digitWidth_pos (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (hn : 0 < n) : 0 < digitWidth L n := by
  apply Finset.sum_pos'
  · intro t _; exact pow_nonneg hL _
  · exact ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩

end GeneralizedKServer.TowerLowerBound

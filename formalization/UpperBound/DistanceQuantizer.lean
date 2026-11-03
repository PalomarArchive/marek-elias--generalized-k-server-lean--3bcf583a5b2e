module

public import UpperBound.DyadicScales

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Dyadic hysteresis for moving pair distances (MT1 and variation bound) -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.DistanceQuantizer

def exponent (x : ℝ) (hx : 0 < x) : ℤ :=
  (exists_mem_Ioc_zpow hx (show (1 : ℝ) < 2 by norm_num)).choose

theorem exponent_spec (x : ℝ) (hx : 0 < x) :
    (2 : ℝ) ^ exponent x hx < x ∧ x ≤ (2 : ℝ) ^ (exponent x hx + 1) :=
  (exists_mem_Ioc_zpow hx (show (1 : ℝ) < 2 by norm_num)).choose_spec

def reset (x : ℝ) : ℝ := if hx : 0 < x then (2 : ℝ) ^ (exponent x hx + 2) else 0

@[simp] theorem reset_zero : reset 0 = 0 := by simp [reset]

theorem reset_spec {x : ℝ} (hx : 0 < x) : 2 * x ≤ reset x ∧ reset x < 4 * x := by
  have he := exponent_spec x hx
  rw [reset, dif_pos hx, show exponent x hx + 2 = (exponent x hx + 1) + 1 by omega,
    DyadicScales.twice_radius, DyadicScales.twice_radius]
  rw [DyadicScales.twice_radius] at he
  constructor <;> linarith

theorem reset_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ reset x := by
  by_cases hp : 0 < x
  · exact (by positivity : 0 ≤ 2 * x).trans (reset_spec hp).1
  · have : x = 0 := by linarith
    simp [this]

theorem reset_dyadic (x : ℝ) : reset x = 0 ∨ ∃ z : ℤ, reset x = (2 : ℝ) ^ z := by
  unfold reset
  split
  · right; exact ⟨_, rfl⟩
  · exact Or.inl rfl

structure State where
  value : ℝ
  anchor : ℝ

def initial : State := ⟨0, 0⟩
def Valid (s : State) : Prop :=
  (s.value = 0 ∧ s.anchor = 0) ∨ (0 < s.anchor ∧ 2 * s.anchor ≤ s.value ∧ s.value < 4 * s.anchor)
def Stay (q x : ℝ) : Prop := 0 < q ∧ q / 8 ≤ x ∧ x ≤ q
def step (s : State) (x : ℝ) : State := if Stay s.value x then s else ⟨reset x, x⟩

theorem initial_valid : Valid initial := Or.inl ⟨rfl, rfl⟩

theorem step_valid (s : State) (hs : Valid s) (x : ℝ) (hx : 0 ≤ x) : Valid (step s x) := by
  unfold step
  split
  · exact hs
  · by_cases hp : 0 < x
    · exact Or.inr ⟨hp, (reset_spec hp).1, (reset_spec hp).2⟩
    · have he : x = 0 := by linarith
      subst x; exact Or.inl ⟨reset_zero, rfl⟩

theorem step_bounds (s : State) (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (step s x).value ∧ (step s x).value ≤ 8 * x := by
  unfold step
  split
  · rename_i h
    exact ⟨h.2.2, by linarith [h.2.1]⟩
  · by_cases hp : 0 < x
    · have hh := reset_spec hp
      constructor <;> dsimp only <;> linarith
    · have he : x = 0 := by linarith
      subst x; simp

theorem reset_change (s : State) (hs : Valid s) (x : ℝ) (hx : 0 ≤ x)
    (h : ¬ Stay s.value x) : |reset x - s.value| ≤ 8 * |x - s.anchor| := by
  rcases hs with ⟨hq, ha⟩ | ⟨ha, hqlo, hqhi⟩
  · rw [hq, ha, sub_zero, sub_zero, abs_of_nonneg hx, abs_of_nonneg (reset_nonneg hx)]
    by_cases hp : 0 < x
    · linarith [(reset_spec hp).2]
    · have he : x = 0 := by linarith
      simp [he]
  · by_cases hp : 0 < x
    · have hr := reset_spec hp
      have hq : 0 < s.value := by linarith
      have hc : x < s.value / 8 ∨ s.value < x := by
        by_contra! hn
        exact h ⟨hq, hn.1, hn.2⟩
      rcases hc with hd | hu
      · have hxa : x ≤ s.anchor := by linarith
        have hrq : reset x ≤ s.value := by linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hrq), abs_of_nonpos (sub_nonpos.mpr hxa)]
        linarith
      · have hax : s.anchor ≤ x := by linarith
        have hqr : s.value ≤ reset x := by linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hqr), abs_of_nonneg (sub_nonneg.mpr hax)]
        linarith
    · have he : x = 0 := by linarith
      subst x
      rw [reset_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s.value),
        zero_sub, abs_neg, abs_of_pos ha]
      linarith

theorem step_credit (s : State) (hs : Valid s) (x y : ℝ) (hy : 0 ≤ y) :
    |(step s y).value - s.value| + 8 * |y - (step s y).anchor| ≤
      8 * |x - s.anchor| + 8 * |y - x| := by
  by_cases h : Stay s.value y
  · rw [step, if_pos h, sub_self, abs_zero, zero_add]
    have ht := abs_sub_le y x s.anchor
    linarith
  · have hc := reset_change s hs y hy h
    rw [step, if_neg h]
    dsimp only
    rw [sub_self, abs_zero, mul_zero, add_zero]
    have ht := abs_sub_le y x s.anchor
    linarith

def run (x : ℕ → ℝ) : ℕ → State
  | 0 => initial
  | n + 1 => step (run x n) (x (n + 1))

theorem run_valid (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (n : ℕ) : Valid (run x n) := by
  induction n with
  | zero => exact initial_valid
  | succ n ih => exact step_valid _ ih _ (hx _)

theorem run_bounds (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (h0 : x 0 = 0) (n : ℕ) :
    x n ≤ (run x n).value ∧ (run x n).value ≤ 8 * x n := by
  cases n with
  | zero => simp [run, initial, h0]
  | succ n => exact step_bounds _ _ (hx _)

theorem variation_credit (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (h0 : x 0 = 0) (N : ℕ) :
    (∑ t ∈ Finset.range N, |(run x (t + 1)).value - (run x t).value|) +
      8 * |x N - (run x N).anchor| ≤ 8 * ∑ t ∈ Finset.range N, |x (t + 1) - x t| := by
  induction N with
  | zero => simp [run, initial, h0]
  | succ n ih =>
    have h := step_credit (run x n) (run_valid x hx n) (x n) (x (n + 1)) (hx _)
    change |(run x (n + 1)).value - (run x n).value| + 8 * |x (n + 1) - (run x (n + 1)).anchor| ≤ _ at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

theorem variation_bound (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (h0 : x 0 = 0) (N : ℕ) :
    (∑ t ∈ Finset.range N, |(run x (t + 1)).value - (run x t).value|) ≤
      8 * ∑ t ∈ Finset.range N, |x (t + 1) - x t| := by
  have h := variation_credit x hx h0 N
  linarith [abs_nonneg (x N - (run x N).anchor)]

theorem run_causal (x y : ℕ → ℝ) (n : ℕ) (h : ∀ t, t ≤ n → x t = y t) : run x n = run y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, h _ le_rfl, ih (fun t ht => h t (by omega))]

theorem run_nonneg (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (n : ℕ) : 0 ≤ (run x n).value := by
  rcases run_valid x hx n with h | h
  · rw [h.1]
  · linarith [h.1, h.2.1]

theorem run_zero : ∀ n, (run (fun _ => 0) n).value = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [run, step, Stay, ih]

theorem run_dyadic (x : ℕ → ℝ) (n : ℕ) :
    (run x n).value = 0 ∨ ∃ z : ℤ, (run x n).value = (2 : ℝ) ^ z := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    change (step (run x n) (x (n + 1))).value = 0 ∨
      ∃ z : ℤ, (step (run x n) (x (n + 1))).value = (2 : ℝ) ^ z
    unfold step
    split
    · exact ih
    · exact reset_dyadic _

theorem dyadic_gap (a b : ℝ) (ha : a = 0 ∨ ∃ z : ℤ, a = (2 : ℝ) ^ z)
    (hb : b = 0 ∨ ∃ z : ℤ, b = (2 : ℝ) ^ z) (hne : a ≠ b) :
    max a b ≤ 2 * |a - b| := by
  have hpos (x : ℝ) (hx : x = 0 ∨ ∃ z : ℤ, x = (2 : ℝ) ^ z) : 0 ≤ x := by
    rcases hx with rfl | ⟨z, rfl⟩ <;> positivity
  have ha0 := hpos a ha
  have hb0 := hpos b hb
  rcases ha with rfl | ⟨m, rfl⟩
  · rw [max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0]; linarith
  rcases hb with rfl | ⟨n, rfl⟩
  · rw [max_eq_left ha0, sub_zero, abs_of_nonneg ha0]; linarith
  have hmn : m ≠ n := fun h => hne (h ▸ rfl)
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · have hh : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
      rw [← DyadicScales.twice_radius]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hab : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by linarith
    rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hh : 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by
      rw [← DyadicScales.twice_radius]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hab : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by linarith
    rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith

end GeneralizedKServer.UpperBound.DistanceQuantizer

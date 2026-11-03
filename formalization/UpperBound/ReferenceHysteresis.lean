module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The causal grid-reference rule and its two potentials (UC8, UC10)

The absolute-error potential proves the deterministic change-count estimate.
The squared-error drop is used by the Bayesian estimate. Both estimates concern
the same update function, including its fixed nearest-grid tie-breaking.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Reference

abbrev Grid (m : ℕ) := Fin (m + 1)
def value {m : ℕ} (q : Grid m) : ℝ := (q.val : ℝ) / m
def eta (m : ℕ) : ℝ := (m : ℝ)⁻¹

theorem eta_pos {m : ℕ} (hm : 0 < m) : 0 < eta m := by unfold eta; positivity
theorem value_nonneg {m : ℕ} (q : Grid m) : 0 ≤ value q := by unfold value; positivity
theorem value_le_one {m : ℕ} (hm : 0 < m) (q : Grid m) : value q ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (show q.val ≤ m by omega)

def nearest (m : ℕ) (p : ℝ) : Grid m :=
  (Finset.univ.exists_min_image (fun q : Grid m => |p - value q|) Finset.univ_nonempty).choose

theorem nearest_min (m : ℕ) (p : ℝ) (q : Grid m) : |p - value (nearest m p)| ≤ |p - value q| :=
  (Finset.univ.exists_min_image (fun q : Grid m => |p - value q|) Finset.univ_nonempty).choose_spec.2 q (Finset.mem_univ q)

theorem exists_close {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ q : Grid m, |p - value q| ≤ eta m / 2 := by
  let n : ℤ := ⌊(m : ℝ) * p + 1 / 2⌋
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr (by positivity)
  have hnm : n ≤ (m : ℤ) := Int.floor_le_iff.mpr (by push_cast; nlinarith)
  let q : Grid m := ⟨n.toNat, by omega⟩
  have hqn : (q.val : ℝ) = n := by dsimp [q]; exact_mod_cast Int.toNat_of_nonneg hn0
  have hfloor := Int.floor_le ((m : ℝ) * p + 1 / 2)
  have hceil := Int.lt_floor_add_one ((m : ℝ) * p + 1 / 2)
  refine ⟨q, ?_⟩
  have herr : |p * (m : ℝ) - n| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp only [n]
    constructor <;> nlinarith
  calc
    _ = |(p * (m : ℝ) - n) / m| := by
      rw [value, hqn]
      congr 1
      field_simp
    _ = |p * (m : ℝ) - n| / m := by rw [abs_div, abs_of_pos hm']
    _ ≤ (1 / 2 : ℝ) / m := div_le_div_of_nonneg_right herr hm'.le
    _ = eta m / 2 := by unfold eta; ring

theorem nearest_close {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |p - value (nearest m p)| ≤ eta m / 2 := by
  obtain ⟨q, hq⟩ := exists_close hm hp hp1
  exact (nearest_min m p q).trans hq

def update {m : ℕ} (p : ℝ) (q : Grid m) : Grid m :=
  if |p - value q| ≤ eta m then q else nearest m p

def changed {m : ℕ} (p : ℝ) (q : Grid m) : ℝ := if update p q = q then 0 else 1

theorem changed_nonneg {m : ℕ} (p : ℝ) (q : Grid m) : 0 ≤ changed p q := by
  unfold changed; split <;> norm_num

theorem update_close {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (q : Grid m) :
    |p - value (update p q)| ≤ eta m := by
  unfold update
  split
  · assumption
  · exact (nearest_close hm hp hp1).trans (by have := eta_pos hm; linarith)

theorem change_spec {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (q : Grid m) (hchange : update p q ≠ q) :
    eta m < |p - value q| ∧ |p - value (update p q)| ≤ eta m / 2 := by
  have hmiss : ¬ |p - value q| ≤ eta m := by
    intro h
    exact hchange (by simp [update, h])
  exact ⟨lt_of_not_ge hmiss, by simpa only [update, if_neg hmiss] using! nearest_close hm hp hp1⟩

theorem absolute_drop {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (q : Grid m) :
    eta m / 2 * changed p q + |p - value (update p q)| ≤ |p - value q| := by
  by_cases he : update p q = q
  · simp [changed, he]
  · obtain ⟨hfar, hnear⟩ := change_spec hm hp hp1 q he
    simp only [changed, if_neg he, mul_one]
    linarith

theorem square_drop {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (q : Grid m) :
    (3 / 4 : ℝ) * (eta m) ^ 2 * changed p q + (p - value (update p q)) ^ 2 ≤ (p - value q) ^ 2 := by
  by_cases he : update p q = q
  · simp [changed, he]
  · obtain ⟨hfar, hnear⟩ := change_spec hm hp hp1 q he
    have hη := (eta_pos hm).le
    have hnew : (p - value (update p q)) ^ 2 ≤ (eta m / 2) ^ 2 := by
      simpa only [sq_abs] using! (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ eta m / 2 by positivity)).mpr hnear
    have hold : (eta m) ^ 2 ≤ (p - value q) ^ 2 := by
      nlinarith [sq_abs (p - value q), mul_self_le_mul_self hη hfar.le]
    simp only [changed, if_neg he, mul_one]
    nlinarith

theorem abs_square_difference_le {p a q : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |(p - q) ^ 2 - (a - q) ^ 2| ≤ 2 * |p - a| := by
  have h : |p + a - 2 * q| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show (p - q) ^ 2 - (a - q) ^ 2 = (p - a) * (p + a - 2 * q) by ring, abs_mul]
  nlinarith [abs_nonneg (p - a)]

def run (m : ℕ) (q₀ : Grid m) (p : ℕ → ℝ) : ℕ → Grid m
  | 0 => q₀
  | n + 1 => update (p (n + 1)) (run m q₀ p n)

theorem absolute_step {m : ℕ} (hm : 0 < m) {a p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (q : Grid m) :
    eta m / 2 * changed p q + |p - value (update p q)| ≤ |a - value q| + |p - a| := by
  exact (absolute_drop hm hp hp1 q).trans ((abs_sub_le p a (value q)).trans_eq (add_comm _ _))

theorem count_variation {m : ℕ} (hm : 0 < m) (q₀ : Grid m) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (h₀ : p 0 = value q₀) (N : ℕ) :
    (∑ t ∈ Finset.range N, changed (p (t + 1)) (run m q₀ p t)) ≤
      2 * m * ∑ t ∈ Finset.range N, |p (t + 1) - p t| := by
  have hpot (n : ℕ) : eta m / 2 * (∑ t ∈ Finset.range n, changed (p (t + 1)) (run m q₀ p t)) +
      |p n - value (run m q₀ p n)| ≤ ∑ t ∈ Finset.range n, |p (t + 1) - p t| := by
    induction n with
    | zero => simp [run, h₀]
    | succ n ih =>
      have hs := absolute_step hm (a := p n) (hp (n + 1)) (hp1 (n + 1)) (run m q₀ p n)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change _ + |p (n + 1) - value (update (p (n + 1)) (run m q₀ p n))| ≤ _
      nlinarith
  have hN := hpot N
  have hη : eta m * m = 1 := by unfold eta; exact inv_mul_cancel₀ (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_left hN hm'.le
  have he (s : ℝ) : (m : ℝ) * (eta m / 2 * s) = s / 2 := by
    calc
      _ = (eta m * m) * s / 2 := by ring
      _ = _ := by rw [hη]; ring
  rw [mul_add, he] at hh
  nlinarith [mul_nonneg hm'.le (abs_nonneg (p N - value (run m q₀ p N)))]

end GeneralizedKServer.UpperBound.Reference

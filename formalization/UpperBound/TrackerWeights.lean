module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Reciprocal square-root ranks and explicit tracker constants (NI6--NI13)

Ranks are zero-based: `denom n = floor(sqrt n)+1 = ceil(sqrt(n+1))`.
All summations retain the multiplicity of named representatives.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.TrackerWeights

def denom (n : ℕ) : ℕ := Nat.sqrt n + 1
def alpha (n : ℕ) : ℝ := 1 / (denom n : ℝ)
def A (M : ℕ) : ℝ := ∑ i ∈ Finset.range M, alpha i
def L (M : ℕ) : ℝ := ∑ i ∈ Finset.range M, alpha i ^ 2
def harmonicSum (Q : ℕ) : ℝ := ∑ j ∈ Finset.range Q, 1 / (j + 1 : ℝ)
def squareSum (Q : ℕ) : ℝ := ∑ j ∈ Finset.range Q, 1 / (j + 1 : ℝ) ^ 2

theorem denom_pos (n : ℕ) : 0 < denom n := by unfold denom; omega
theorem alpha_pos (n : ℕ) : 0 < alpha n := by
  have : (0 : ℝ) < denom n := by exact_mod_cast denom_pos n
  unfold alpha
  positivity

theorem denom_mono : Monotone denom := fun _ _ h => Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1
theorem alpha_antitone : Antitone alpha := by
  intro i j hij
  apply one_div_le_one_div_of_le (by exact_mod_cast denom_pos i)
  exact_mod_cast denom_mono hij

theorem denom_spec (n : ℕ) : (denom n - 1) ^ 2 ≤ n ∧ n < denom n ^ 2 := by
  constructor
  · simpa [denom, Nat.pow_two] using! Nat.sqrt_le n
  · exact Nat.sqrt_lt'.mp (by unfold denom; omega)

theorem denom_minimal (n a : ℕ) : denom n ≤ a ↔ n + 1 ≤ a ^ 2 := by
  change Nat.sqrt n + 1 ≤ a ↔ _
  rw [Nat.add_one_le_iff, Nat.sqrt_lt']
  omega

theorem denom_block {Q n : ℕ} (h0 : Q ^ 2 ≤ n) (h1 : n < (Q + 1) ^ 2) : denom n = Q + 1 := by
  have hl : Q ≤ Nat.sqrt n := Nat.le_sqrt'.mpr h0
  have hu : Nat.sqrt n < Q + 1 := Nat.sqrt_lt'.mpr h1
  unfold denom
  omega

/-- Each denominator `a` occurs exactly `2a-1` times through a square. -/
theorem sum_by_blocks (f : ℕ → ℝ) (Q : ℕ) :
    (∑ n ∈ Finset.range (Q ^ 2), f (denom n)) =
      ∑ j ∈ Finset.range Q, (2 * j + 1 : ℝ) * f (j + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hle : Q ^ 2 ≤ (Q + 1) ^ 2 := by gcongr; omega
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, Finset.sum_range_succ]
    congr 1
    have he : (∑ n ∈ Finset.Ico (Q ^ 2) ((Q + 1) ^ 2), f (denom n)) =
        ∑ _n ∈ Finset.Ico (Q ^ 2) ((Q + 1) ^ 2), f (Q + 1) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [denom_block (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2]
    rw [he]
    have hcard : (Q + 1) ^ 2 - Q ^ 2 = 2 * Q + 1 := by
      have he : (Q + 1) ^ 2 = Q ^ 2 + (2 * Q + 1) := by ring
      omega
    simp [hcard, Nat.cast_add, Nat.cast_mul]

theorem A_square (Q : ℕ) : A (Q ^ 2) = 2 * Q - harmonicSum Q := by
  unfold A alpha harmonicSum
  rw [sum_by_blocks (fun n => 1 / (n : ℝ))]
  have he (j : ℕ) : (2 * j + 1 : ℝ) * (1 / (j + 1 : ℕ)) = 2 - 1 / (j + 1 : ℝ) := by
    push_cast
    field_simp
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem L_square (Q : ℕ) : L (Q ^ 2) = 2 * harmonicSum Q - squareSum Q := by
  unfold L alpha harmonicSum squareSum
  rw [sum_by_blocks (fun n => (1 / (n : ℝ)) ^ 2)]
  have he (j : ℕ) : (2 * j + 1 : ℝ) * (1 / (j + 1 : ℕ)) ^ 2 =
      2 * (1 / (j + 1 : ℝ)) - 1 / (j + 1 : ℝ) ^ 2 := by
    push_cast
    field_simp
    ring
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem harmonicSum_pos {Q : ℕ} (hQ : 0 < Q) : 0 < harmonicSum Q := by
  unfold harmonicSum
  exact Finset.sum_pos (fun j _ => by positivity) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hQ))

theorem A_pos {M : ℕ} (hM : 0 < M) : 0 < A M :=
  Finset.sum_pos (fun i _ => alpha_pos i) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hM))

theorem log_lt_harmonicSum {Q : ℕ} (hQ : 0 < Q) : Real.log Q < harmonicSum Q := by
  have hh : (harmonic Q : ℝ) = harmonicSum Q := by
    simp [harmonic, harmonicSum, one_div]
  have hl := log_add_one_le_harmonic Q
  rw [hh] at hl
  exact (Real.log_lt_log (by exact_mod_cast hQ) (by exact_mod_cast Nat.lt_succ_self Q)).trans_le hl

theorem squareSum_bound {Q : ℕ} (hQ : 0 < Q) : squareSum Q ≤ 2 - 1 / (Q : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hQ)
  induction n with
  | zero => norm_num [squareSum, Finset.sum_range_succ]
  | succ n ih =>
    have ih := ih (by omega)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hn' : (0 : ℝ) < n + 2 := by positivity
    have hstep : 1 / (n + 2 : ℝ) ^ 2 ≤ 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) := by
      field_simp
      nlinarith
    have he : squareSum (n + 2) = squareSum (n + 1) + 1 / (n + 2 : ℝ) ^ 2 := by
      norm_num [squareSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_assoc]
    change squareSum (n + 2) ≤ 2 - 1 / (n + 2 : ℕ)
    rw [he]
    push_cast at ih ⊢
    linarith

theorem squareSum_lt_two {Q : ℕ} (hQ : 0 < Q) : squareSum Q < 2 := by
  have h := squareSum_bound hQ
  have hp : (0 : ℝ) < 1 / Q := by positivity
  linarith

theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  convert Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 by norm_num) using 1 <;> norm_num

def q (θ : ℝ) : ℕ := ⌈6 / θ⌉₊
def Q (θ : ℝ) : ℕ := 2 ^ q θ
def M (θ : ℝ) : ℕ := 4 ^ q θ
def denominator (θ : ℝ) : ℝ := θ * L (M θ) - 4 * (1 - θ)
def gamma (θ : ℝ) : ℝ := denominator θ / A (M θ)
def B (θ : ℝ) : ℝ := A (M θ) ^ 2 / denominator θ

theorem M_eq_square (θ : ℝ) : M θ = Q θ ^ 2 := by
  unfold M Q
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem M_pos (θ : ℝ) : 0 < M θ := by unfold M; positivity
theorem Q_pos (θ : ℝ) : 0 < Q θ := by unfold Q; positivity

theorem q_pos {θ : ℝ} (hθ : 0 < θ) : 0 < q θ := Nat.ceil_pos.mpr (by positivity)

theorem L_lower {θ : ℝ} (hθ : 0 < θ) : 8 / θ - 2 < L (M θ) := by
  rw [M_eq_square, L_square]
  have hh := log_lt_harmonicSum (Q_pos θ)
  have hs := squareSum_lt_two (Q_pos θ)
  have hq : 6 / θ ≤ (q θ : ℝ) := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q θ := by exact_mod_cast q_pos hθ
  have hl : (4 / θ : ℝ) < Real.log (Q θ) := by
    unfold Q
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h1 := mul_lt_mul_of_pos_left two_thirds_lt_log_two hq0
    have h2 := mul_le_mul_of_nonneg_right hq (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have he : (6 / θ) * (2 / 3 : ℝ) = 4 / θ := by ring
    rw [he] at h2
    exact h2.trans_lt h1
  rw [show (8 : ℝ) / θ = 2 * (4 / θ) by ring]
  linarith

theorem denominator_gt_four {θ : ℝ} (hθ : 0 < θ) : 4 < denominator θ := by
  have h := mul_lt_mul_of_pos_left (L_lower hθ) hθ
  have he : θ * (8 / θ - 2) = 8 - 2 * θ := by field_simp
  rw [he] at h
  unfold denominator
  linarith

theorem gamma_pos {θ : ℝ} (hθ : 0 < θ) : 0 < gamma θ :=
  div_pos (lt_trans (by norm_num) (denominator_gt_four hθ)) (A_pos (M_pos θ))

theorem B_pos {θ : ℝ} (hθ : 0 < θ) : 0 < B θ :=
  div_pos (sq_pos_of_pos (A_pos (M_pos θ))) (lt_trans (by norm_num) (denominator_gt_four hθ))

theorem B_lt_M {θ : ℝ} (hθ : 0 < θ) : B θ < M θ := by
  have hA : A (M θ) < 2 * Q θ := by
    rw [M_eq_square, A_square]
    linarith [harmonicSum_pos (Q_pos θ)]
  have hA0 := (A_pos (M_pos θ)).le
  have hQ0 : (0 : ℝ) < Q θ := by exact_mod_cast Q_pos θ
  have hs : A (M θ) ^ 2 < 4 * (M θ : ℝ) := by
    rw [M_eq_square] at hA hA0 ⊢
    push_cast
    nlinarith
  have hd := denominator_gt_four hθ
  have hM0 : (0 : ℝ) < M θ := by exact_mod_cast M_pos θ
  unfold B
  apply (div_lt_iff₀ (by linarith : 0 < denominator θ)).mpr
  nlinarith

theorem gamma_mul_B {θ : ℝ} (hθ : 0 < θ) : gamma θ * B θ = A (M θ) := by
  have hA := A_pos (M_pos θ)
  have hd := denominator_gt_four hθ
  unfold gamma B
  field_simp

end GeneralizedKServer.UpperBound.TrackerWeights

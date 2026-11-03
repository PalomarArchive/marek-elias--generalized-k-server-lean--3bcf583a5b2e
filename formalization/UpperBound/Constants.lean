module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Baseline constants, equations (1)--(3)

`bounds D k` lists `B₀, …, Bₖ₋₁`. Building its tail first implements the
descending recursion. `Q` is the manuscript's `N`, renamed to avoid the lower
bound's unrelated recurrence. All integers remain symbolic.
-/

namespace GeneralizedKServer.UpperBound.Constants

open scoped BigOperators

def nextBound (D : ℕ) (bs : List ℕ) : ℕ :=
  (D + bs.sum ^ 2) * 2 ^ ((bs.map (· + 1)).prod - 1) - bs.sum ^ 2

def bounds (D : ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun _ bs => nextBound D bs :: bs)

@[simp] theorem bounds_zero (D : ℕ) : bounds D 0 = [] := rfl

@[simp] theorem bounds_succ (D n : ℕ) :
    bounds D (n + 1) = nextBound D (bounds D n) :: bounds D n := rfl

@[simp] theorem bounds_length (D n : ℕ) : (bounds D n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bounds_zero, bounds_succ, ih]

theorem bounds_drop (D n j : ℕ) : (bounds D n).drop j = bounds D (n - j) := by
  induction n generalizing j with
  | zero => simp [bounds_zero, bounds_succ]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j => simpa [bounds_zero, bounds_succ] using! ih j

def B (k D : ℕ) (d : Fin k) : ℕ := (bounds D k)[d.val]'(by simpa only [bounds_length] using! d.isLt)
def C (k D : ℕ) (d : Fin k) : ℕ := ((bounds D k).drop (d.val + 1)).sum
def Q (k D : ℕ) (d : Fin k) : ℕ :=
  (((bounds D k).drop (d.val + 1)).map (· + 1)).prod

theorem bounds_eq_ofFn (k D : ℕ) : bounds D k = List.ofFn (B k D) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [B]

/-- The tail consists exactly of dimensions strictly larger than `d`. -/
theorem tail_eq_ofFn (k D : ℕ) (d : Fin k) :
    (bounds D k).drop (d.val + 1) =
      List.ofFn (fun j : Fin (k - (d.val + 1)) =>
        B k D ⟨d.val + 1 + j.val, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [B]

private theorem get_bound (D n j : ℕ) (hj : j < n) :
    (bounds D n)[j]'(by simpa using! hj) = nextBound D (bounds D (n - (j + 1))) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [bounds_zero, bounds_succ]
    | succ j => simpa [bounds_zero, bounds_succ, Nat.succ_sub_succ_eq_sub] using! ih j (by omega)

theorem B_recurrence (k D : ℕ) (d : Fin k) :
    B k D d = (D + C k D d ^ 2) * 2 ^ (Q k D d - 1) - C k D d ^ 2 := by
  rw [B, get_bound D k d.val d.isLt]
  simp only [C, Q, bounds_drop, nextBound]

theorem nextBound_add (D : ℕ) (bs : List ℕ) :
    nextBound D bs + bs.sum ^ 2 = (D + bs.sum ^ 2) * 2 ^ ((bs.map (· + 1)).prod - 1) := by
  apply Nat.sub_add_cancel
  calc
    bs.sum ^ 2 ≤ D + bs.sum ^ 2 := Nat.le_add_left _ _
    _ ≤ (D + bs.sum ^ 2) * 2 ^ ((bs.map (· + 1)).prod - 1) :=
      Nat.le_mul_of_pos_right _ (by positivity)

theorem le_nextBound (D : ℕ) (bs : List ℕ) : D ≤ nextBound D bs := by
  have h := nextBound_add D bs
  have hmul : D + bs.sum ^ 2 ≤
      (D + bs.sum ^ 2) * 2 ^ ((bs.map (· + 1)).prod - 1) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem le_B (k D : ℕ) (d : Fin k) : D ≤ B k D d := by
  rw [B, get_bound D k d.val d.isLt]
  exact le_nextBound _ _

/-- Natural subtraction in (1) does not truncate a negative integer. -/
theorem B_add (k D : ℕ) (d : Fin k) :
    B k D d + C k D d ^ 2 = (D + C k D d ^ 2) * 2 ^ (Q k D d - 1) := by
  rw [B, get_bound D k d.val d.isLt]
  simpa only [C, Q, bounds_drop] using! nextBound_add D (bounds D (k - (d.val + 1)))

@[simp] theorem B_last (n D : ℕ) : B (n + 1) D (Fin.last n) = D := by
  change (bounds D (n + 1))[n]'(by simp) = D
  rw [get_bound D (n + 1) n (by omega)]
  simp [bounds_zero, bounds_succ, nextBound]

private theorem succ_prod_pos (bs : List ℕ) : 0 < (bs.map (· + 1)).prod := by
  induction bs with
  | nil => simp
  | cons b bs ih => simpa only [List.map_cons, List.prod_cons] using! Nat.mul_pos (by omega) ih

theorem Q_pos (k D : ℕ) (d : Fin k) : 0 < Q k D d := succ_prod_pos _

def H (k D : ℕ) : ℕ := ((bounds D k).map (· + 1)).prod
def F (k D : ℕ) : ℕ := H k D ^ H k D
def gamma (k D : ℕ) : ℕ := (1 + 2 * D * F k D) ^ k
def m (k D : ℕ) : ℕ := 4 * F k D * gamma k D
def M (k D : ℕ) : ℕ := 4 ^ (24 * F k D * D)
def factor (k D : ℕ) : ℕ := 163840000 * M k D ^ 6 * k ^ 2 * 4 ^ k * m k D ^ 3

theorem H_eq_prod (k D : ℕ) : H k D = ∏ d : Fin k, (B k D d + 1) := by
  rw [H, bounds_eq_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

theorem C_eq_sum (k D : ℕ) (d : Fin k) :
    C k D d = ∑ j : Fin (k - (d.val + 1)), B k D ⟨d.val + 1 + j.val, by omega⟩ := by
  rw [C, tail_eq_ofFn, List.sum_ofFn]

theorem Q_eq_prod (k D : ℕ) (d : Fin k) :
    Q k D d = ∏ j : Fin (k - (d.val + 1)), (B k D ⟨d.val + 1 + j.val, by omega⟩ + 1) := by
  rw [Q, tail_eq_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

theorem H_pos (k D : ℕ) : 0 < H k D := succ_prod_pos _
theorem F_pos (k D : ℕ) : 0 < F k D := pow_pos (H_pos k D) _
theorem gamma_pos (k D : ℕ) : 0 < gamma k D := by unfold gamma; positivity
theorem m_pos (k D : ℕ) : 0 < m k D := by
  unfold m; exact Nat.mul_pos (Nat.mul_pos (by decide) (F_pos k D)) (gamma_pos k D)
theorem M_pos (k D : ℕ) : 0 < M k D := by unfold M; positivity
theorem factor_pos (k D : ℕ) (hk : 0 < k) : 0 < factor k D := by
  unfold factor
  have := M_pos k D
  have := m_pos k D
  positivity

/-- Intermediate conversion factors from Sections 5 and 9. -/
noncomputable def C_U (k D : ℕ) : ℝ := (64 / 3 : ℝ) * k * 2 ^ k * (m k D : ℝ) ^ 2
def C_R (k D : ℕ) : ℝ := 2 ^ (k + 3) * k * m k D
noncomputable def C_H (k D : ℕ) : ℝ := 400 ^ 2 * (M k D : ℝ) ^ 6 * C_U k D * C_R k D

theorem six_C_H (k D : ℕ) : 6 * C_H k D = (factor k D : ℝ) := by
  unfold C_H C_U C_R factor
  push_cast
  have hp : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using! mul_pow (2 : ℝ) 2 k
  rw [pow_add, hp]
  ring

end GeneralizedKServer.UpperBound.Constants

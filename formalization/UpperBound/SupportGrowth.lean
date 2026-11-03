module

public import UpperBound.SupportProfiles

/-! # Growth of the support recurrence

Integer inequalities avoid logarithms and fractional powers in Lemma 4.1.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.SupportRecurrence

theorem P_pos (r : ℕ) : 0 < P r := by
  rw [P_eq_prod]
  exact Finset.prod_pos (fun _ _ => Nat.zero_lt_succ _)

theorem recurrence_add {r : ℕ} (hr : 0 < r) :
    b r + C r ^ 2 = (r + C r ^ 2) * 2 ^ (P r - 1) := by
  rw [recurrence hr, Nat.sub_add_cancel]
  have he : 1 ≤ 2 ^ (P r - 1) := Nat.one_le_pow _ _ (by decide)
  nlinarith

theorem pow_P_le_b {r : ℕ} (hr : 0 < r) : 2 ^ (P r - 1) ≤ b r := by
  have h := recurrence_add hr
  have he : 1 ≤ 2 ^ (P r - 1) := Nat.one_le_pow _ _ (by decide)
  nlinarith

theorem P_last {r : ℕ} (hr : 2 ≤ r) : r * b (r - 1) + 1 ≤ P r := by
  rw [P_eq_prod]
  have hm : r - 1 ∈ Finset.Ico 1 r := by simp only [Finset.mem_Ico]; omega
  have h := Finset.single_le_prod (f := fun s => r.choose s * b s + 1) (fun s (_ : s ∈ Finset.Ico 1 r) => Nat.succ_le_succ (Nat.zero_le _)) hm
  have hc : r.choose (r - 1) = r := by
    have h := Nat.choose_succ_self_right (r - 1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using h
  simpa only [hc] using h

theorem growth_lower {r : ℕ} (hr : 2 ≤ r) : 2 ^ (r * b (r - 1)) ≤ b r :=
  (Nat.pow_le_pow_right (by decide) (by have := P_last hr; omega)).trans (pow_P_le_b (by omega))

theorem b_mono : Monotone b := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · have h := growth_lower (r := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    exact (Nat.le_of_lt (Nat.lt_pow_self (n := b n) (by decide : 1 < 2))).trans
      ((Nat.pow_le_pow_right (by decide) (by nlinarith : b n ≤ (n + 1) * b n)).trans h)

theorem twenty_le_b {r : ℕ} (hr : 2 ≤ r) : 20 ≤ b r := by
  simpa only [b_two] using b_mono hr

theorem P_large {r : ℕ} (hr : 3 ≤ r) : 16 ≤ P r := by
  have h := P_last (r := r) (by omega)
  have hb := twenty_le_b (r := r - 1) (by omega)
  nlinarith

/-- The elementary exponential domination needed for the profile product. -/
theorem sixteen_sq_le_pow {n : ℕ} (hn : 16 ≤ n) : 16 * n ^ 2 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; omega
    rw [he]
    nlinarith

theorem P_square_le_b {r : ℕ} (hr : 3 ≤ r) : 16 * P r ^ 2 ≤ b r :=
  (sixteen_sq_le_pow (P_large hr)).trans (pow_P_le_b (by omega))

theorem square_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ (n := r)]; nlinarith

/-- Equation (10), without real exponentiation. -/
theorem exponential_lower {r : ℕ} (hr : 4 ≤ r) : 2 ^ (r ^ 2) ≤ b (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => rw [show 4 - 1 = 3 by decide, b_three]; norm_num
  | succ r hr ih =>
    have hb : r ^ 2 ≤ b (r - 1) := (Nat.le_of_lt (Nat.lt_pow_self (n := r ^ 2) (by decide : 1 < 2))).trans ih
    have he : (r + 1) ^ 2 ≤ r * b (r - 1) := by
      have hm := Nat.mul_le_mul_left r hb
      nlinarith [Nat.mul_le_mul_right (r ^ 2) hr]
    simpa only [Nat.add_sub_cancel] using
      (Nat.pow_le_pow_right (by decide) he).trans (growth_lower (r := r) (by omega))

theorem power_square_le_b {r : ℕ} (hr : 4 ≤ r) : (r ^ r) ^ 2 ≤ b (r - 1) := by
  calc
    (r ^ r) ^ 2 = (r ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r 2]
    _ ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left (square_le_two_pow hr) _
    _ = 2 ^ (r ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ b (r - 1) := exponential_lower hr

theorem choose_step_le (r s : ℕ) (hs : s ≤ r) : (r + 1).choose s ≤ (r + 1) * r.choose s := by
  have h := Nat.choose_mul_succ_eq r s
  have he : 1 ≤ r + 1 - s := by omega
  nlinarith

theorem P_step {r : ℕ} (hr : 2 ≤ r) :
    P (r + 1) ≤ (r + 1) ^ (r + 1) * b r * P r := by
  have hb : 1 ≤ b r := b_pos (by omega)
  have hprod : (∏ s ∈ Finset.Ico 1 r, ((r + 1).choose s * b s + 1)) ≤
      (r + 1) ^ (r - 1) * P r := by
    rw [P_eq_prod, ← Nat.card_Ico, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro s hs
    have hc := choose_step_le r s (by have := (Finset.mem_Ico.mp hs).2; omega)
    nlinarith
  rw [P_eq_prod, Finset.prod_Ico_succ_top (by omega : 1 ≤ r), Nat.choose_succ_self_right]
  calc
    _ ≤ ((r + 1) ^ (r - 1) * P r) * ((r + 2) * b r) :=
      Nat.mul_le_mul hprod (by nlinarith)
    _ = ((r + 1) ^ (r - 1) * (r + 2)) * b r * P r := by ring
    _ ≤ ((r + 1) ^ (r - 1) * (r + 1) ^ 2) * b r * P r := by gcongr; nlinarith
    _ = _ := by rw [← pow_add, show r - 1 + 2 = r + 1 by omega]

theorem P_le_previous {r : ℕ} (hr : 3 ≤ r) :
    P r ≤ r ^ r * b (r - 1) * P (r - 1) := by
  have h := P_step (r := r - 1) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using h

theorem four_P_le_square {r : ℕ} (hr : 4 ≤ r) : 4 * P r ≤ b (r - 1) ^ 2 := by
  have hp := power_square_le_b hr
  have hq := P_square_le_b (r := r - 1) (by omega)
  have hm := Nat.mul_le_mul hp hq
  have hlin : 4 * r ^ r * P (r - 1) ≤ b (r - 1) := by nlinarith
  have hmul := Nat.mul_le_mul_right (b (r - 1)) hlin
  have hP := P_le_previous (r := r) (by omega)
  nlinarith

theorem C_le_previous {r : ℕ} (hr : 1 ≤ r) : C r ≤ 2 ^ r * b (r - 1) := by
  rw [C_eq_sum]
  calc
    _ ≤ ∑ s ∈ Finset.Ico 1 r, r.choose s * b (r - 1) := by
      apply Finset.sum_le_sum
      intro s hs
      exact Nat.mul_le_mul_left _ (b_mono (by have := (Finset.mem_Ico.mp hs).2; omega))
    _ ≤ ∑ s ∈ Finset.range (r + 1), r.choose s * b (r - 1) := by
      apply Finset.sum_le_sum_of_subset
      intro s hs
      simp only [Finset.mem_range]
      have := (Finset.mem_Ico.mp hs).2
      omega
    _ = _ := by rw [← Finset.sum_mul, Nat.sum_range_choose]

theorem coefficient_le_pow {r : ℕ} (hr : 1 ≤ r) :
    r + C r ^ 2 ≤ 2 ^ (2 * (r + b (r - 1)) + 1) := by
  have hb : b (r - 1) ≤ 2 ^ b (r - 1) := (Nat.lt_pow_self (by decide)).le
  have hc : C r ≤ 2 ^ (r + b (r - 1)) := by
    rw [pow_add]
    exact (C_le_previous hr).trans (Nat.mul_le_mul_left _ hb)
  have hc2 := Nat.pow_le_pow_left hc 2
  rw [← pow_mul, Nat.mul_comm (r + b (r - 1)) 2] at hc2
  have hrr : r ≤ 2 ^ (2 * (r + b (r - 1))) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 2 * (r + b (r - 1))))
  rw [pow_succ (a := 2)]
  omega

/-- The first assertion of Lemma 4.1. -/
theorem b_le_pow_square {r : ℕ} (hr : 3 ≤ r) : b r ≤ 2 ^ (b (r - 1) ^ 2) := by
  by_cases he : r = 3
  · subst r
    exact b_three_lt.le.trans (Nat.pow_le_pow_right (by decide) (by norm_num))
  have hr4 : 4 ≤ r := by omega
  have hb20 := twenty_le_b (r := r - 1) (by omega)
  have hlarge := exponential_lower hr4
  have hrr : r ≤ b (r - 1) := by
    have hh := (Nat.lt_pow_self (n := r ^ 2) (by decide : 1 < 2)).le.trans hlarge
    nlinarith
  have hc := coefficient_le_pow (r := r) (by omega)
  have hp := four_P_le_square hr4
  have he : 2 * (r + b (r - 1)) + 1 + (P r - 1) ≤ b (r - 1) ^ 2 := by
    have hm := Nat.mul_le_mul_right (b (r - 1)) hb20
    have hsub := Nat.sub_le (P r) 1
    nlinarith
  calc
    b r ≤ (r + C r ^ 2) * 2 ^ (P r - 1) := by rw [recurrence (by omega)]; exact Nat.sub_le _ _
    _ ≤ 2 ^ (2 * (r + b (r - 1)) + 1) * 2 ^ (P r - 1) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (2 * (r + b (r - 1)) + 1 + (P r - 1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

end GeneralizedKServer.UpperBound.SupportRecurrence

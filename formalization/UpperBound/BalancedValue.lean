module

public import UpperBound.BalancedProduct

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The exact quotient/remainder formula for the balanced product -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.BalancedProduct
variable {k : ℕ}

theorem balanced_value (hk : 0 < k) (q : Fin k → ℕ)
    (hbal : ∀ i j, q i ≤ q j + 1) :
    weight q = (1 + 2 * (((∑ i, q i) / k : ℕ) : ℝ)) ^ (k - (∑ i, q i) % k) *
      (3 + 2 * (((∑ i, q i) / k : ℕ) : ℝ)) ^ ((∑ i, q i) % k) := by
  classical
  obtain ⟨i₀, _, hmin⟩ := (Finset.univ : Finset (Fin k)).exists_min_image q
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let a := q i₀
  let B := Finset.univ.filter (fun i => q i = a + 1)
  let b := B.card
  have hvalues (i : Fin k) : q i = a ∨ q i = a + 1 := by
    have h₁ := hmin i (Finset.mem_univ _)
    have h₂ := hbal i i₀
    change a ≤ q i at h₁
    change q i ≤ a + 1 at h₂
    omega
  have hsub : B ⊆ Finset.univ.erase i₀ := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro hh
    subst i
    change a = a + 1 at he
    omega
  have hb : b < k := by
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hh
    change b ≤ k - 1 at hh
    omega
  have he (i : Fin k) : q i = a + if q i = a + 1 then 1 else 0 := by
    rcases hvalues i with hi | hi <;> simp [hi]
  have hsum : (∑ i, q i) = b + k * a := by
    calc
      _ = ∑ i : Fin k, (a + if q i = a + 1 then 1 else 0) := Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Finset.sum_boole]; change k * a + b = b + k * a; omega
  have hdiv : (∑ i, q i) / k = a := by
    rw [hsum, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hb, zero_add]
  have hmod : (∑ i, q i) % k = b := by
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hnot : (Finset.univ.filter (fun i => ¬ q i = a + 1)).card = k - b := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun i => q i = a + 1)
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    change b + _ = k at hh
    omega
  rw [hdiv, hmod]
  unfold weight
  have hfactor (i : Fin k) : (1 + 2 * q i : ℝ) = if q i = a + 1 then (3 + 2 * a : ℝ) else (1 + 2 * a : ℝ) := by
    rcases hvalues i with hi | hi
    · simp [hi]
    · simp [hi]; ring
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, hnot]
  change (3 + 2 * a : ℝ) ^ b * (1 + 2 * a : ℝ) ^ (k - b) = _
  ring

def bound (k n : ℕ) : ℕ := (1 + 2 * (n / k)) ^ (k - n % k) * (3 + 2 * (n / k)) ^ (n % k)

theorem bound_pos (k n : ℕ) : 0 < bound k n := by unfold bound; positivity

theorem product_le (hk : 0 < k) (n : ℕ) (p : Fin k → ℕ) (hp : (∑ i, p i) ≤ n) :
    (∏ i, (1 + 2 * p i : ℝ)) ≤ (bound k n : ℝ) := by
  obtain ⟨q, hq, hmax⟩ := exists_maximizer (k := k) n
  have hs := maximizer_full hk n q hq hmax
  have hv := balanced_value hk q (maximizer_balanced n q hq hmax)
  have hh := hmax p hp
  rw [hv, hs] at hh
  simpa only [bound, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using! hh

end GeneralizedKServer.UpperBound.BalancedProduct

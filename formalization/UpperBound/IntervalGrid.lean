module

public import UpperBound.IntervalVertices

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The envelope on an arbitrary common breakpoint grid

Endpoints as well as caps are included in the grid. This gives a direct
multiaffine reduction, without optimizing endpoint vectors first.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

theorem segment_eq_product {N : ℕ} (x : Fin N → ℝ) (l b : Fin N) :
    segment x l b = (1 - x l) * ∏ q ∈ Finset.Ioc l b, x q := by
  have he (q : Fin N) : (if q = l then 1 - x q else if l < q ∧ q ≤ b then x q else 1) =
      (if q = l then 1 - x q else 1) * (if l < q ∧ q ≤ b then x q else 1) := by
    by_cases hq : q = l
    · subst q; simp
    · simp [hq]
  unfold segment
  simp only [he, Finset.prod_mul_distrib]
  have hleft : (∏ q : Fin N, if q = l then 1 - x q else 1) = 1 - x l := by simp
  rw [hleft]
  congr 1
  rw [← Finset.prod_filter]
  congr 1
  ext q
  simp

def ratios {N : ℕ} (t : ℕ → ℝ) : Fin N → ℝ := fun q => t q.val / t (q.val + 1)

theorem ratio_product {N : ℕ} (t : ℕ → ℝ) (ht : ∀ n, 0 < n → n ≤ N → 0 < t n)
    (l b : Fin N) (hlb : l ≤ b) :
    (∏ q ∈ Finset.Ioc l b, ratios t q) = t (l.val + 1) / t (b.val + 1) := by
  have H (n : ℕ) : ∀ (hn : n < N) (l : Fin N), l.val ≤ n →
      (∏ q ∈ Finset.Ioc l (⟨n, hn⟩ : Fin N), ratios t q) = t (l.val + 1) / t (n + 1) := by
    induction n with
    | zero =>
      intro hn l hl
      have he : l = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hl)
      subst l
      simp [ne_of_gt (ht 1 (by omega) (by omega))]
    | succ n ih =>
      intro hn l hl
      by_cases he : l.val = n + 1
      · have hel : l = ⟨n + 1, hn⟩ := Fin.ext he
        subst l
        simp [ne_of_gt (ht (n + 2) (by omega) (by omega))]
      · have hln : l.val ≤ n := by omega
        let p : Fin N := ⟨n, by omega⟩
        let q : Fin N := ⟨n + 1, hn⟩
        have hset : Finset.Ioc l q = insert q (Finset.Ioc l p) := by
          ext r
          simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.ext_iff, Fin.lt_iff_val_lt_val,
            Fin.le_iff_val_le_val, p, q]
          omega
        change (∏ q' ∈ Finset.Ioc l q, ratios t q') = _
        rw [hset, Finset.prod_insert (by simp [p, q]), ih p.isLt l hln]
        have ht0 := ne_of_gt (ht (n + 1) (by omega) (by omega))
        have ht1 := ne_of_gt (ht (n + 2) (by omega) (by omega))
        simp only [ratios, q]
        field_simp
  exact H b.val b.isLt l hlb

theorem segment_ratios {N : ℕ} (t : ℕ → ℝ) (ht : ∀ n, 0 < n → n ≤ N → 0 < t n)
    (l b : Fin N) (hlb : l ≤ b) :
    segment (ratios t) l b = (t (l.val + 1) - t l.val) / t (b.val + 1) := by
  rw [segment_eq_product, ratio_product t ht l b hlb]
  unfold ratios
  have htl := ne_of_gt (ht (l.val + 1) (by omega) (by omega))
  have htb := ne_of_gt (ht (b.val + 1) (by omega) (by omega))
  field_simp

def gridIntegral {M N : ℕ} (α : ℕ → ℝ) (t : ℕ → ℝ) (a : Fin M → ℕ) (i : Fin M) : ℝ :=
  ∑ l : Fin N, if l.val < a i then (t (l.val + 1) - t l.val) * α ((active a l).card - 1) else 0

theorem grid_sum_eq_polynomial {M N : ℕ} (c : Fin M → ℝ) (α : ℕ → ℝ)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < n → n ≤ N → 0 < t n)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (ha : ∀ i, a i ≤ (b i).val + 1) :
    (∑ i, c i / t ((b i).val + 1) * gridIntegral (N := N) α t a i) =
      polynomial c α a b (ratios t) := by
  unfold gridIntegral polynomial
  simp only [Finset.mul_sum, active, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hl : l.val < a i
  · rw [if_pos hl, if_pos hl, segment_ratios t ht l (b i) (by have := ha i; omega)]
    ring
  · simp [hl]

/-- The convolution bound implies the full breakpoint envelope. No endpoint
maximality or strict ordering of the caps is assumed. -/
theorem grid_envelope {M N : ℕ} (c α : ℕ → ℝ)
    (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i) (hα : Antitone α) (hα0 : ∀ i, 0 ≤ α i)
    (t : ℕ → ℝ) (ht0 : t 0 = 0) (htm : Monotone t)
    (ht : ∀ n, 0 < n → n ≤ N → 0 < t n)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (ha : ∀ i, a i ≤ (b i).val + 1) (hb : Monotone b)
    (C : ℝ) (hC : ∀ r ≤ M, (∑ j ∈ Finset.range r, c j * α (r - 1 - j)) ≤ C) :
    (∑ i, c i.val / t ((b i).val + 1) * gridIntegral (N := N) α t a i) ≤ C := by
  rw [grid_sum_eq_polynomial _ α t ht a b ha]
  apply le_of_vertices
  · intro q
    exact div_nonneg (ht0 ▸ htm (Nat.zero_le q.val)) (ht _ (by omega) (by omega)).le
  · intro q
    exact (div_le_one (ht _ (by omega) (by omega))).mpr (htm (by omega))
  · intro v
    obtain ⟨r, hr, h⟩ := vertex_le_convolution c α hc hc0 hα hα0 a b ha hb v
    exact h.trans (hC r hr)

end GeneralizedKServer.UpperBound.IntervalPolynomial

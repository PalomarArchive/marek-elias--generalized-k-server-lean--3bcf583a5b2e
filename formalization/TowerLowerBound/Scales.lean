module

public import TowerLowerBound.LineEmbedding

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Explicit fixed scales: an unscaled prefix recurrence followed by one common
rescaling. All witnesses depend only on the dimension, multiplicity, and error. -/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

def rawTotal (K L : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => rawTotal K L i + (1 + K * rawTotal K L i) * digitWidth L (N i)

theorem rawTotal_nonneg (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (i : ℕ) :
    0 ≤ rawTotal K L i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hw : 0 ≤ digitWidth L (N i) := (digitWidth_pos L hL _ (N_pos i)).le
    exact add_nonneg ih (mul_nonneg (by positivity) hw)

theorem rawTotal_pos (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (d : ℕ) (hd : 0 < d) :
    0 < rawTotal K L d := by
  cases d with
  | zero => omega
  | succ i =>
    have ht := rawTotal_nonneg K L hK hL i
    have hscale : 0 < 1 + K * rawTotal K L i := by positivity
    have hw := digitWidth_pos L hL (N i) (N_pos i)
    exact add_pos_of_nonneg_of_pos ht (mul_pos hscale hw)

theorem rawTotal_sum (K L : ℝ) (d : ℕ) :
    rawTotal K L d = ∑ i ∈ Finset.range d, (1 + K * rawTotal K L i) * digitWidth L (N i) := by
  induction d with
  | zero => simp [rawTotal]
  | succ d ih => rw [rawTotal, Finset.sum_range_succ, ih]

theorem fin_prefix_sum {n : ℕ} (f : ℕ → ℝ) (s : Fin n) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < s), f t.val) = ∑ t ∈ Finset.range s.val, f t := by
  apply Finset.sum_bij (fun t _ => t.val)
  · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  · intro t _ u _ h; exact Fin.ext h
  · intro t ht
    have hs : t < s.val := Finset.mem_range.mp ht
    exact ⟨⟨t, hs.trans s.isLt⟩, by simp [show (⟨t, hs.trans s.isLt⟩ : Fin n) < s from hs], rfl⟩
  · intro t _; rfl

structure Scales (d h : ℕ) (η : ℝ) where
  Λ : ℕ
  large : 3 ≤ Λ
  δ : Fin d → ℝ
  δ_pos : ∀ i, 0 < δ i
  separation : 2 * (h : ℝ) ≤ η * ((Λ : ℝ) - 2)
  hierarchy : ∀ i : Fin d,
    (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), δ j * digitWidth (Λ : ℝ) (N j.val)) ≤
      η / (2 * (h : ℝ)) * δ i * ((Λ : ℝ) - 2) / ((Λ : ℝ) - 1)
  total : (h : ℝ) * (∑ i : Fin d, δ i * digitWidth (Λ : ℝ) (N i.val)) = η

def Scales.diameter {d h η} (S : Scales d h η) (i : Fin d) : ℝ :=
  S.δ i * digitWidth (S.Λ : ℝ) (N i.val)

theorem Scales.base_ge {d h η} (S : Scales d h η) : (3 : ℝ) ≤ S.Λ := by
  exact_mod_cast S.large

theorem exists_scales (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (η : ℝ) (hη : 0 < η) :
    Nonempty (Scales d h η) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨Λ, hΛ⟩ := exists_nat_gt (3 + 2 * (h : ℝ) / η)
  have hr : 0 < 2 * (h : ℝ) / η := div_pos (by positivity) hη
  have hΛ3 : (3 : ℝ) < Λ := by linarith
  have hΛnat : 3 ≤ Λ := by exact_mod_cast hΛ3.le
  have hΛ1 : 0 < (Λ : ℝ) - 1 := by linarith
  have hΛ2 : 0 < (Λ : ℝ) - 2 := by linarith
  have hsep : 2 * (h : ℝ) ≤ η * ((Λ : ℝ) - 2) := by
    have h := (div_lt_iff₀ hη).mp (show 2 * (h : ℝ) / η < (Λ : ℝ) - 2 by linarith)
    nlinarith
  let K : ℝ := (2 * (h : ℝ) / η) * (((Λ : ℝ) - 1) / ((Λ : ℝ) - 2))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht := rawTotal_pos K (Λ : ℝ) hK (by linarith) d hd
  let q : ℝ := η / ((h : ℝ) * rawTotal K (Λ : ℝ) d)
  have hq : 0 < q := div_pos hη (mul_pos hhR ht)
  let δ : Fin d → ℝ := fun i => q * (1 + K * rawTotal K (Λ : ℝ) i.val)
  have hδ : ∀ i, 0 < δ i := by
    intro i
    have := rawTotal_nonneg K (Λ : ℝ) hK (by linarith) i.val
    dsimp [δ]; positivity
  have lower : ∀ i : Fin d,
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), δ j * digitWidth (Λ : ℝ) (N j.val)) =
        q * rawTotal K (Λ : ℝ) i.val := by
    intro i
    simp only [δ, mul_assoc]
    rw [← Finset.mul_sum,
      fin_prefix_sum (fun t => (1 + K * rawTotal K (Λ : ℝ) t) * digitWidth (Λ : ℝ) (N t)) i,
      ← rawTotal_sum]
  have htotal : (∑ i : Fin d, δ i * digitWidth (Λ : ℝ) (N i.val)) = q * rawTotal K (Λ : ℝ) d := by
    simp only [δ, mul_assoc]
    rw [← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun t => (1 + K * rawTotal K (Λ : ℝ) t) * digitWidth (Λ : ℝ) (N t)) d,
      ← rawTotal_sum]
  refine ⟨⟨Λ, hΛnat, δ, hδ, hsep, ?_, ?_⟩⟩
  · intro i
    rw [lower]
    have extra : 0 ≤ η / (2 * (h : ℝ)) * ((Λ : ℝ) - 2) / ((Λ : ℝ) - 1) := by positivity
    have heq : η / (2 * (h : ℝ)) * (1 + K * rawTotal K (Λ : ℝ) i.val) *
        ((Λ : ℝ) - 2) / ((Λ : ℝ) - 1) =
        rawTotal K (Λ : ℝ) i.val + η / (2 * (h : ℝ)) * ((Λ : ℝ) - 2) / ((Λ : ℝ) - 1) := by
      dsimp [K]
      field_simp
      ring
    have hi : rawTotal K (Λ : ℝ) i.val ≤
        η / (2 * (h : ℝ)) * (1 + K * rawTotal K (Λ : ℝ) i.val) *
        ((Λ : ℝ) - 2) / ((Λ : ℝ) - 1) := by rw [heq]; linarith
    convert mul_le_mul_of_nonneg_left hi hq.le using 1; dsimp [δ]; ring
  · rw [htotal]
    dsimp [q]
    field_simp

end GeneralizedKServer.TowerLowerBound

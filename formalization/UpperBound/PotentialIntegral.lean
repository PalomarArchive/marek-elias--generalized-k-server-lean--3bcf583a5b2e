module

public import UpperBound.OrderedPotential

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Layer-cake identity for the ordered potential -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory Set
namespace GeneralizedKServer.UpperBound.OrderedPotential

def tail {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin M, if t < sorted u j then α j.val else 0

theorem tail_integrable {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (a b : ℝ) :
    IntervalIntegrable (tail α u) volume a b := by
  have h (j : Fin M) : IntervalIntegrable (fun t : ℝ => if t < sorted u j then α j.val else 0) volume a b := by
    have hc : IntervalIntegrable (fun _ : ℝ => α j.val) volume a b := intervalIntegrable_const
    exact ⟨hc.1.indicator measurableSet_Iio, hc.2.indicator measurableSet_Iio⟩
  convert IntervalIntegrable.sum Finset.univ (fun j _ => h j) using 1
  ext t
  simp [tail]

theorem tail_integral {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) {D : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hD : ∀ i, u i ≤ D) :
    (∫ t in (0 : ℝ)..D, tail α u t) = value α u := by
  unfold tail
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have he : (fun t : ℝ => if t < sorted u j then α j.val else 0) =ᵐ[volume]
        (Iic (sorted u j)).indicator (fun _ => α j.val) := by
      filter_upwards [Iio_ae_eq_Iic (μ := volume) (a := sorted u j)] with t ht
      change (t < sorted u j) = (t ≤ sorted u j) at ht
      simp only [indicator, mem_Iic]
      simp only [ht]
    rw [intervalIntegral.integral_congr_ae (he.mono (fun _ h _ => h))]
    have hi := intervalIntegral.integral_indicator (f := fun _ : ℝ => α j.val) (μ := volume)
      (show sorted u j ∈ Icc 0 D from ⟨hu (Tuple.sort u j), hD (Tuple.sort u j)⟩)
    change (∫ t in (0 : ℝ)..D, (Iic (sorted u j)).indicator (fun _ => α j.val) t) = _ at hi
    rw [hi, intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  · intro j _
    have h : IntervalIntegrable (fun _ : ℝ => α j.val) volume 0 D := intervalIntegrable_const
    exact ⟨h.1.indicator measurableSet_Iio, h.2.indicator measurableSet_Iio⟩

def tailRank (M : ℕ) (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin M, if k ≤ j.val then α j.val else 0

theorem tail_eq_rank {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (t : ℝ) :
    tail α u t = tailRank M α (count u t) := by
  apply Finset.sum_congr rfl
  intro j _
  have h := sorted_le_iff u j t
  have he : t < sorted u j ↔ count u t ≤ j.val := by constructor <;> intro hh <;> contrapose! hh <;> simp_all
  simp only [he]

theorem tailRank_step (M : ℕ) (α : ℕ → ℝ) {k : ℕ} (hk : k < M) :
    tailRank M α k - tailRank M α (k + 1) = α k := by
  rw [tailRank, tailRank, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin M)]
  · simp
  · intro j _ hj
    have hj' : j.val ≠ k := fun h => hj (Fin.ext h)
    by_cases h : k ≤ j.val
    · have h' : k + 1 ≤ j.val := by omega
      simp [h, h']
    · have h' : ¬ k + 1 ≤ j.val := by omega
      simp [h, h']
  · simp

theorem count_update_same {M : ℕ} (u : Fin M → ℝ) (i : Fin M) (v t : ℝ)
    (h : u i ≤ t ↔ v ≤ t) : count (Function.update u i v) t = count u t := by
  unfold count
  congr 1
  ext j
  by_cases hj : j = i
  · subst j; simp [h]
  · simp [Function.update_of_ne hj]

theorem count_update_between {M : ℕ} (u : Fin M → ℝ) (i : Fin M) (v t : ℝ)
    (hu : u i ≤ t) (hv : t < v) : count (Function.update u i v) t + 1 = count u t := by
  have he : (Finset.univ.filter (fun j => Function.update u i v j ≤ t)) =
      (Finset.univ.filter (fun j => u j ≤ t)).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [not_le.mpr hv]
    · simp [hj]
  unfold count
  rw [he, Finset.card_erase_of_mem (by simp [hu])]
  have hp : 0 < (Finset.univ.filter (fun j => u j ≤ t)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hu]⟩
  omega

theorem tail_update {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (i : Fin M) (v : ℝ)
    (hv : u i ≤ v) (t : ℝ) :
    tail α (Function.update u i v) t - tail α u t =
      if u i ≤ t ∧ t < v then α (count u t - 1) else 0 := by
  rw [tail_eq_rank, tail_eq_rank]
  by_cases ht : u i ≤ t ∧ t < v
  · rw [if_pos ht]
    have hc := count_update_between u i v t ht.1 ht.2
    have hbound : count u t ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_fin M)
    have hk : count (Function.update u i v) t < M := by omega
    rw [← hc, Nat.add_sub_cancel, tailRank_step M α hk]
  · rw [if_neg ht]
    have he : u i ≤ t ↔ v ≤ t := by
      constructor
      · intro hh; exact le_of_not_gt (fun hlt => ht ⟨hh, hlt⟩)
      · exact hv.trans
    rw [count_update_same u i v t he, sub_self]

end GeneralizedKServer.UpperBound.OrderedPotential

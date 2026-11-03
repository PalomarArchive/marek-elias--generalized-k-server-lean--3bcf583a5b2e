module

public import UpperBound.IntervalPolynomial

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The retained-index bound at every adjacent-ratio vertex -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

theorem vertexSegment_unique {N : ℕ} {v : Fin N → Bool} {l l' b : Fin N}
    (hl : l ≤ b) (hl' : l' ≤ b) (h : vertexSegment v l b) (h' : vertexSegment v l' b) : l = l' := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht | ht
  · have hh := h.2 l' ht hl'
    simp [h'.1] at hh
  · have hh := h'.2 l ht hl
    simp [h.1] at hh

theorem vertexSegment_order {N : ℕ} {v : Fin N → Bool} {l l' b b' : Fin N}
    (hl : l ≤ b) (hb : b ≤ b') (h : vertexSegment v l b) (h' : vertexSegment v l' b') : l ≤ l' := by
  by_contra hn
  have hh := h'.2 l (lt_of_not_ge hn) (hl.trans hb)
  simp [h.1] at hh

def retained {M N : ℕ} (a : Fin M → ℕ) (b : Fin M → Fin N) (v : Fin N → Bool) : Finset (Fin M) :=
  Finset.univ.filter (fun i => ∃ l : Fin N, l.val < a i ∧ vertexSegment v l (b i))

theorem polynomial_vertex_sum {M N : ℕ} (c : Fin M → ℝ) (α : ℕ → ℝ)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (ha : ∀ i, a i ≤ (b i).val + 1) (v : Fin N → Bool)
    (pick : retained a b v → Fin N)
    (hp : ∀ i, (pick i).val < a i.val ∧ vertexSegment v (pick i) (b i.val)) :
    polynomial c α a b (fun q => bit (v q)) =
      ∑ i : retained a b v, c i.val * α ((active a (pick i)).card - 1) := by
  let f (i : Fin M) (l : Fin N) : ℝ :=
    if l.val < a i ∧ vertexSegment v l (b i) then c i * α ((active a l).card - 1) else 0
  have he : polynomial c α a b (fun q => bit (v q)) = ∑ i, ∑ l, f i l := by
    unfold polynomial
    simp only [Finset.mul_sum, active, Finset.sum_filter, segment_vertex]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < a i <;> by_cases hv : vertexSegment v l (b i) <;>
      simp [f, active, hl, hv, mul_comm]
  rw [he]
  have hout (i : Fin M) (hi : i ∉ retained a b v) : (∑ l, f i l) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hn : ¬ (l.val < a i ∧ vertexSegment v l (b i)) :=
      fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, h⟩⟩)
    exact if_neg hn
  have hsum : (∑ i, ∑ l, f i l) = ∑ i ∈ retained a b v, ∑ l, f i l :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hout i hi)).symm
  rw [hsum, ← Finset.sum_coe_sort (retained a b v) (fun i => ∑ l, f i l)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (pick i)]
  · simp [f, hp i]
  · intro l _ hne
    have hn : ¬ (l.val < a i.val ∧ vertexSegment v l (b i.val)) := by
      intro hh
      apply hne
      exact vertexSegment_unique (by have := ha i.val; omega)
        (by have := ha i.val; have := (hp i).1; omega) hh.2 (hp i).2
    exact if_neg hn
  · simp

theorem index_le_orderEmb {M : ℕ} (R : Finset (Fin M)) (j : Fin R.card) :
    j.val ≤ (R.orderEmbOfFin rfl j).val := by
  let e := R.orderEmbOfFin rfl
  have hsub : (Finset.Iio j).image e ⊆ Finset.Iio (e j) := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Iio.mpr (e.strictMono (Finset.mem_Iio.mp ht))
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ e.injective, Fin.card_Iio] using! hc

theorem vertex_le_convolution {M N : ℕ} (c α : ℕ → ℝ)
    (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i) (hα : Antitone α) (hα0 : ∀ i, 0 ≤ α i)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (ha : ∀ i, a i ≤ (b i).val + 1)
    (hb : Monotone b) (v : Fin N → Bool) :
    ∃ r ≤ M, polynomial (fun i => c i.val) α a b (fun q => bit (v q)) ≤
      ∑ j ∈ Finset.range r, c j * α (r - 1 - j) := by
  let R := retained a b v
  have hex (i : R) : ∃ l : Fin N, l.val < a i.val ∧ vertexSegment v l (b i.val) :=
    (Finset.mem_filter.mp i.property).2
  choose pick hp using hex
  have hcount (j : Fin R.card) : R.card - j.val ≤ (active a (pick (R.orderIsoOfFin rfl j))).card := by
    let e := R.orderIsoOfFin rfl
    let tail : Finset (Fin R.card) := Finset.univ.filter (fun t => j ≤ t)
    have hsub : tail.image (fun t => (e t).val) ⊆ active a (pick (e j)) := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have hjt := (Finset.mem_filter.mp ht).2
      have hpj := hp (e j)
      have hpt := hp (e t)
      have hcap : a (e j).val ≤ (b (e j).val).val + 1 := ha (e j).val
      have hstart : (pick (e j)).val < a (e j).val := hpj.1
      have hle : pick (e j) ≤ pick (e t) :=
        vertexSegment_order (show pick (e j) ≤ b (e j).val from by
          change (pick (e j)).val ≤ (b (e j).val).val
          omega) (hb (e.monotone hjt)) hpj.2 hpt.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hv : (pick (e j)).val ≤ (pick (e t)).val := hle
        omega⟩
    have hinj : Function.Injective (fun t => (e t).val) := Subtype.val_injective.comp e.injective
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at hcard
    have ht : tail.card = R.card - j.val := by
      have he : tail = Finset.Ici j := by ext t; simp [tail]
      rw [he]
      simp
    rw [ht] at hcard
    exact hcard
  refine ⟨R.card, (Finset.card_le_univ R).trans_eq (Fintype.card_fin M), ?_⟩
  rw [polynomial_vertex_sum (fun i => c i.val) α a b ha v pick hp]
  rw [← (R.orderIsoOfFin rfl).toEquiv.sum_comp]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  have hα' : α ((active a (pick (R.orderIsoOfFin rfl j))).card - 1) ≤ α (R.card - 1 - j.val) :=
    hα (by have := hcount j; omega)
  have hc' : c (R.orderIsoOfFin rfl j).val.val ≤ c j.val := hc (index_le_orderEmb R j)
  exact mul_le_mul hc' hα' (hα0 _) (hc0 _)

end GeneralizedKServer.UpperBound.IntervalPolynomial

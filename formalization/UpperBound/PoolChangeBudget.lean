module

public import UpperBound.FixedRadialTarget

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The largest changed scale is charged to total named-pool movement -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.QuantizedPools
variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X]

def changeWeight (A : ℕ → Fin P → X) (t : ℕ) (ij : Fin P × Fin P) : ℝ :=
  if ij.1 < ij.2 ∧ entry A t ij.1 ij.2 ≠ entry A (t + 1) ij.1 ij.2 then
    max (entry A t ij.1 ij.2) (entry A (t + 1) ij.1 ij.2) else 0

def changeRadius (A : ℕ → Fin P → X) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (changeWeight A t)

omit [NeZero P] in
theorem changeWeight_nonneg (A : ℕ → Fin P → X) (t : ℕ) (ij : Fin P × Fin P) :
    0 ≤ changeWeight A t ij := by
  unfold changeWeight
  split
  · exact (entry_nonneg A t _ _).trans (le_max_left _ _)
  · exact le_rfl

theorem changeRadius_nonneg (A : ℕ → Fin P → X) (t : ℕ) : 0 ≤ changeRadius A t :=
  (changeWeight_nonneg A t (0, 0)).trans (Finset.le_sup' (changeWeight A t) (Finset.mem_univ _))

theorem entry_agreement (A : ℕ → Fin P → X) (t : ℕ) :
    SingleLinkage.AgreementAbove (entry A t) (entry A (t + 1)) (changeRadius A t) := by
  have hup (i j : Fin P) (hij : i < j) (hne : entry A t i j ≠ entry A (t + 1) i j) :
      max (entry A t i j) (entry A (t + 1) i j) ≤ changeRadius A t := by
    have h := Finset.le_sup' (changeWeight A t) (Finset.mem_univ (i, j))
    simpa [changeWeight, hij, hne, changeRadius] using! h
  intro i j hne
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact max_le_iff.mp (hup i j hij hne)
  · simp at hne
  · have h := hup j i hji (by simpa only [entry_comm A _ j i] using! hne)
    simpa only [entry_comm A _ j i] using! max_le_iff.mp h

theorem changeRadius_le_variation (A : ℕ → Fin P → X) (t : ℕ) :
    changeRadius A t ≤ 2 * ∑ i : Fin P, ∑ j : Fin P,
      if i < j then |entry A (t + 1) i j - entry A t i j| else 0 := by
  have hsum : changeRadius A t ≤ ∑ ij : Fin P × Fin P, changeWeight A t ij := by
    apply Finset.sup'_le
    intro ij _
    exact Finset.single_le_sum (fun ab _ => changeWeight_nonneg A t ab) (Finset.mem_univ ij)
  refine hsum.trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold changeWeight
  by_cases hij : i < j
  · by_cases he : entry A t i j = entry A (t + 1) i j
    · simp [hij, he]
    · simp only [hij, ne_eq, he, not_false_eq_true, and_self, if_true]
      simpa only [abs_sub_comm] using!
        DistanceQuantizer.dyadic_gap _ _ (entry_dyadic A t i j) (entry_dyadic A (t + 1) i j) he
  · simp [hij]

omit [MetricSpace X] [NeZero P] in
theorem pair_charge (m : Fin P → ℝ) :
    (∑ i : Fin P, ∑ j : Fin P, if i < j then m i + m j else 0) =
      (P - 1 : ℕ) * ∑ i, m i := by
  have hs (i j : Fin P) : (if i < j then m i + m j else 0) =
      (if i < j then m i else 0) + (if i < j then m j else 0) := by split <;> simp_all
  simp_rw [hs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then m j else 0)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : (∑ j : Fin P, if i < j then m i else 0) = (P - 1 - i.val : ℕ) * m i := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext j; simp
    rw [he, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]
  have h₂ : (∑ j : Fin P, if j < i then m i else 0) = (i.val : ℝ) * m i := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext j; simp
    rw [he, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [h₁, h₂, ← add_mul, ← Nat.cast_add]
  congr 2
  omega

omit [NeZero P] in
theorem pair_distance_variation (A B : Fin P → X) (i j : Fin P) :
    |dist (B i) (B j) - dist (A i) (A j)| ≤ dist (A i) (B i) + dist (A j) (B j) := by
  apply abs_le.mpr
  constructor
  · have h := dist_triangle (A i) (B i) (A j)
    have h' := dist_triangle (B i) (B j) (A j)
    rw [dist_comm (B j) (A j)] at h'
    linarith
  · have h := dist_triangle (B i) (A i) (B j)
    have h' := dist_triangle (A i) (A j) (B j)
    rw [dist_comm (B i) (A i)] at h
    linarith

theorem total_change_budget (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (N : ℕ) :
    (∑ t ∈ Finset.range N, changeRadius A t) ≤
      16 * (P - 1 : ℕ) * ∑ t ∈ Finset.range N, ∑ j, dist (A t j) (A (t + 1) j) := by
  calc
    _ ≤ ∑ t ∈ Finset.range N, 2 * ∑ i : Fin P, ∑ j : Fin P,
        if i < j then |entry A (t + 1) i j - entry A t i j| else 0 :=
      Finset.sum_le_sum (fun t _ => changeRadius_le_variation A t)
    _ = 2 * ∑ i : Fin P, ∑ j : Fin P, if i < j then
        ∑ t ∈ Finset.range N, |entry A (t + 1) i j - entry A t i j| else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    _ ≤ 2 * ∑ i : Fin P, ∑ j : Fin P, if i < j then
        8 * ∑ t ∈ Finset.range N, (dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j)) else 0 := by
      gcongr with i _ j _
      split
      · exact (entry_variation A h₀ N i j).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun t _ => pair_distance_variation (A t) (A (t + 1)) i j)) (by norm_num))
      · exact le_rfl
    _ = _ := by
      have hs (i j : Fin P) : (if i < j then 8 * ∑ t ∈ Finset.range N,
          (dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j)) else 0) =
          8 * ∑ t ∈ Finset.range N, if i < j then
          dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j) else 0 := by split <;> simp_all
      simp_rw [hs, ← Finset.mul_sum]
      have hswap : (∑ i : Fin P, ∑ j : Fin P, ∑ t ∈ Finset.range N,
          if i < j then dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j) else 0) =
          ∑ t ∈ Finset.range N, ∑ i : Fin P, ∑ j : Fin P,
          if i < j then dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j) else 0 := by
        calc
          _ = ∑ i : Fin P, ∑ t ∈ Finset.range N, ∑ j : Fin P,
              if i < j then dist (A t i) (A (t + 1) i) + dist (A t j) (A (t + 1) j) else 0 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      rw [hswap]
      simp_rw [pair_charge, ← Finset.mul_sum]
      ring

end GeneralizedKServer.UpperBound.QuantizedPools

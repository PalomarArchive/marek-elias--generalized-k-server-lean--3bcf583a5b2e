module

public import UpperBound.ReferenceHysteresis

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Maximum-weight discrepancy metric on a finite grid (RS2) -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators NNReal
namespace GeneralizedKServer.UpperBound.WeightedProfiles
universe u
variable {I : Type u} [Fintype I]

def nnDistance (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) : ℝ≥0 :=
  Finset.univ.sup (fun i => if v i = w i then 0 else c i)

def distance (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) : ℝ := nnDistance c v w

theorem nonneg (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) : 0 ≤ distance c v w :=
  (nnDistance c v w).property

theorem self (c : I → ℝ≥0) {m : ℕ} (v : I → Reference.Grid m) : distance c v v = 0 := by
  simp [distance, nnDistance]

theorem comm (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) : distance c v w = distance c w v := by
  simp only [distance, nnDistance, eq_comm]

theorem weight_le (c : I → ℝ≥0) {m : ℕ} {v w : I → Reference.Grid m} (i : I) (hi : v i ≠ w i) :
    (c i : ℝ) ≤ distance c v w := by
  have h := Finset.le_sup (f := fun j => if v j = w j then (0 : ℝ≥0) else c j) (Finset.mem_univ i)
  simpa only [if_neg hi] using! h

theorem le_iff (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) {r : ℝ} (hr : 0 ≤ r) :
    distance c v w ≤ r ↔ ∀ i, v i ≠ w i → (c i : ℝ) ≤ r := by
  constructor
  · intro h i hi
    exact (weight_le c i hi).trans h
  · intro h
    change nnDistance c v w ≤ (⟨r, hr⟩ : ℝ≥0)
    apply Finset.sup_le
    intro i _
    by_cases hi : v i = w i
    · simp only [if_pos hi]; exact bot_le
    · simpa only [if_neg hi] using! h i hi

theorem agree_of_lt (c : I → ℝ≥0) {m : ℕ} {v w : I → Reference.Grid m} {i : I}
    (h : distance c v w < c i) : v i = w i := by
  by_contra hi
  exact (not_le_of_gt h) (weight_le c i hi)

theorem triangle_max (c : I → ℝ≥0) {m : ℕ} (v w z : I → Reference.Grid m) :
    distance c v z ≤ max (distance c v w) (distance c w z) := by
  apply (le_iff c v z (le_trans (nonneg c v w) (le_max_left _ _))).mpr
  intro i hi
  by_cases hvw : v i = w i
  · exact (weight_le c i (show w i ≠ z i by simpa only [← hvw] using! hi)).trans (le_max_right _ _)
  · exact (weight_le c i hvw).trans (le_max_left _ _)

theorem eq_of_zero (c : I → ℝ≥0) (hc : ∀ i, 0 < c i) {m : ℕ} {v w : I → Reference.Grid m}
    (h : distance c v w = 0) : v = w := by
  funext i
  apply agree_of_lt c
  rw [h]
  exact hc i

def metric (c : I → ℝ≥0) (hc : ∀ i, 0 < c i) (m : ℕ) : MetricSpace (I → Reference.Grid m) where
  dist := distance c
  dist_self := self c
  dist_comm := comm c
  dist_triangle v w z := (triangle_max c v w z).trans (max_le_add_of_nonneg (nonneg c v w) (nonneg c w z))
  eq_of_dist_eq_zero := eq_of_zero c hc

theorem ultrametric (c : I → ℝ≥0) (hc : ∀ i, 0 < c i) (m : ℕ) :
    @IsUltrametricDist (I → Reference.Grid m) (metric c hc m).toDist := by
  letI := metric c hc m
  exact ⟨triangle_max c⟩

theorem le_changed_sum (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m) :
    distance c v w ≤ ∑ i, if v i = w i then (0 : ℝ) else c i := by
  apply (le_iff c v w (Finset.sum_nonneg (fun i _ => by split <;> positivity))).mpr
  intro i hi
  have h := Finset.single_le_sum (s := (Finset.univ : Finset I))
    (f := fun j => if v j = w j then (0 : ℝ) else c j)
    (fun j _ => by split <;> positivity) (Finset.mem_univ i)
  simpa only [if_neg hi] using! h

theorem exists_weight_of_pos (c : I → ℝ≥0) {m : ℕ} (v w : I → Reference.Grid m)
    (hpos : 0 < distance c v w) : ∃ i, distance c v w = c i := by
  have hI : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [distance, nnDistance, he] at hpos
  let f : I → ℝ≥0 := fun i => if v i = w i then 0 else c i
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_max_image f hI
  have he : nnDistance c v w = f i := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hi)
  by_cases hvw : v i = w i
  · have hz : distance c v w = 0 := by simp [distance, he, f, hvw]
    linarith
  · exact ⟨i, by simp only [distance, he, f, if_neg hvw]⟩

end GeneralizedKServer.UpperBound.WeightedProfiles

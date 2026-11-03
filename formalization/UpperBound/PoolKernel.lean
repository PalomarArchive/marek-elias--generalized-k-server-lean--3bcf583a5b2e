module

public import UpperBound.MaximalCoupling
public import UpperBound.JointLaw

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A probability-valued retraction onto a finite named pool (MR2) -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

namespace FiniteLaw
variable {A B : Type*} [Fintype A] [Fintype B]

theorem map_support (p : FiniteLaw A) (f : A → B) (b : B) (hb : p.map f b ≠ 0) :
    ∃ a, p a ≠ 0 ∧ f a = b := by
  by_contra! h
  apply hb
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : f a = b
  · have hp : p a = 0 := by by_contra hn; exact h a hn ha
    simp [ha, hp]
  · simp [ha]

theorem expect_le_of_support (p : FiniteLaw A) (f : A → ℝ) (C : ℝ)
    (h : ∀ a, p a ≠ 0 → f a ≤ C) : p.expect f ≤ C := by
  rw [← p.expect_const C]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) (p.nonneg a)

end FiniteLaw

namespace PoolKernel
variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X]

def nearest (A : Fin P → X) (x : X) : Fin P :=
  (Finset.univ.exists_min_image (fun j => dist x (A j)) Finset.univ_nonempty).choose

def radius (A : Fin P → X) (x : X) : ℝ := dist x (A (nearest A x))

theorem radius_le (A : Fin P → X) (x : X) (j : Fin P) : radius A x ≤ dist x (A j) :=
  (Finset.univ.exists_min_image (fun j => dist x (A j)) Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ _)

theorem radius_nonneg (A : Fin P → X) (x : X) : 0 ≤ radius A x := dist_nonneg

theorem radius_eq_zero (A : Fin P → X) (x : X) : radius A x = 0 ↔ ∃ j, A j = x := by
  constructor
  · intro h; exact ⟨nearest A x, (dist_eq_zero.mp h).symm⟩
  · rintro ⟨j, rfl⟩
    exact le_antisymm (by simpa using! radius_le A (A j) j) (radius_nonneg A _)

def weight (A : Fin P → X) (x : X) (j : Fin P) : ℝ := max 0 (2 * radius A x - dist x (A j))
def weightSum (A : Fin P → X) (x : X) : ℝ := ∑ j, weight A x j

theorem weight_nonneg (A : Fin P → X) (x : X) (j : Fin P) : 0 ≤ weight A x j := le_max_left _ _

theorem nearest_weight (A : Fin P → X) (x : X) : weight A x (nearest A x) = radius A x := by
  change max 0 (2 * radius A x - radius A x) = radius A x
  rw [show 2 * radius A x - radius A x = radius A x by ring, max_eq_right (radius_nonneg A x)]

theorem radius_le_weightSum (A : Fin P → X) (x : X) : radius A x ≤ weightSum A x := by
  rw [← nearest_weight A x]
  exact Finset.single_le_sum (fun j _ => weight_nonneg A x j) (Finset.mem_univ _)

def names (A : Fin P → X) (x : X) (ha : 0 < radius A x) : FiniteLaw (Fin P) where
  prob j := weight A x j / weightSum A x
  nonneg j := div_nonneg (weight_nonneg A x j) ((ha.le).trans (radius_le_weightSum A x))
  total := by rw [← Finset.sum_div]; exact div_self (ha.trans_le (radius_le_weightSum A x)).ne'

variable [Fintype X]

def law (A : Fin P → X) (x : X) : FiniteLaw X :=
  if h : 0 < radius A x then (names A x h).map A else FiniteLaw.pure x

theorem law_fix (A : Fin P → X) (j : Fin P) : law A (A j) = FiniteLaw.pure (A j) := by
  have h := (radius_eq_zero A (A j)).mpr ⟨j, rfl⟩
  simp [law, h]

theorem law_positive (A : Fin P → X) (x : X) (ha : 0 < radius A x) :
    law A x = (names A x ha).map A := dif_pos ha

theorem law_support (A : Fin P → X) (x z : X) (hz : law A x z ≠ 0) :
    (∃ j, A j = z) ∧ dist x z ≤ 2 * radius A x := by
  by_cases ha : 0 < radius A x
  · rw [law_positive A x ha] at hz
    obtain ⟨j, hj, rfl⟩ := FiniteLaw.map_support _ A z hz
    have hw : weight A x j ≠ 0 := by intro h; apply hj; simp [names, h]
    have hpos : 0 < 2 * radius A x - dist x (A j) := by
      have := lt_of_le_of_ne (weight_nonneg A x j) (Ne.symm hw)
      simpa only [weight, lt_max_iff, lt_self_iff_false, false_or] using! this
    exact ⟨⟨j, rfl⟩, by linarith⟩
  · have hr : radius A x = 0 := le_antisymm (le_of_not_gt ha) (radius_nonneg A x)
    have hz' : z = x := by
      by_contra h
      apply hz
      simp [law, ha, FiniteLaw.pure_apply, h]
    subst z
    exact ⟨(radius_eq_zero A x).mp hr, by simp [hr]⟩

omit [Fintype X] in
theorem radius_shift_le (A B : Fin P → X) (x y : X) (h : ℝ)
    (hh : ∀ j, dist (A j) (B j) ≤ h) : radius A x ≤ radius B y + dist x y + h := by
  calc
    _ ≤ dist x (A (nearest B y)) := radius_le A x _
    _ ≤ dist x y + dist y (B (nearest B y)) + dist (B (nearest B y)) (A (nearest B y)) :=
      (dist_triangle x y _).trans (by linarith [dist_triangle y (B (nearest B y)) (A (nearest B y))])
    _ ≤ _ := by rw [dist_comm (B _)]; change _ ≤ dist y (B (nearest B y)) + _ + _; linarith [hh (nearest B y)]

omit [Fintype X] in
theorem radius_variation (A B : Fin P → X) (x y : X) (h : ℝ)
    (hh : ∀ j, dist (A j) (B j) ≤ h) : |radius A x - radius B y| ≤ dist x y + h := by
  have h₁ := radius_shift_le A B x y h hh
  have h₂ := radius_shift_le B A y x h (fun j => by simpa only [dist_comm] using! hh j)
  rw [dist_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [NeZero P] [Fintype X] in
theorem distance_variation (A B : Fin P → X) (x y : X) (h : ℝ)
    (hh : ∀ j, dist (A j) (B j) ≤ h) (j : Fin P) :
    |dist x (A j) - dist y (B j)| ≤ dist x y + h := by
  have h₁ := dist_triangle x y (A j)
  have h₂ := dist_triangle y (B j) (A j)
  have h₃ := dist_triangle y x (B j)
  have h₄ := dist_triangle x (A j) (B j)
  rw [dist_comm (B j) (A j)] at h₂
  rw [dist_comm y x] at h₃
  exact abs_le.mpr ⟨by linarith [hh j], by linarith [hh j]⟩

omit [Fintype X] in
theorem weight_variation (A B : Fin P → X) (x y : X) (h : ℝ)
    (hh : ∀ j, dist (A j) (B j) ≤ h) (j : Fin P) :
    |weight A x j - weight B y j| ≤ 3 * (dist x y + h) := by
  have ha := abs_le.mp (radius_variation A B x y h hh)
  have hd := abs_le.mp (distance_variation A B x y h hh j)
  have he : 0 ≤ dist x y + h := by
    have hp : 0 ≤ h := dist_nonneg.trans (hh j)
    positivity
  unfold weight
  rw [abs_le]
  simp only [max_def]
  constructor <;> split_ifs <;> linarith

end PoolKernel
end GeneralizedKServer.UpperBound

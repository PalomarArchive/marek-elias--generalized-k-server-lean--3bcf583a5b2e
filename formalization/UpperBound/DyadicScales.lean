module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite common dyadic scales, including the zero-diameter case -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

structure DyadicScales (X : Fin k → Type u) [∀ i, MetricSpace (X i)] where
  lo : ℤ
  hi : ℤ
  ordered : lo ≤ hi
  fine : ∀ i (x y : X i), 0 < dist x y → (2 : ℝ) ^ lo < dist x y
  coarse : ∀ i (x y : X i), dist x y ≤ (2 : ℝ) ^ hi

namespace DyadicScales

theorem exists_scales [∀ i, Fintype (X i)] : Nonempty (DyadicScales X) := by
  let P := (i : Fin k) × (X i × X i)
  let d : P → ℝ := fun p => dist p.2.1 p.2.2
  let positive := (Finset.univ.image d).filter (fun r => 0 < r)
  have hlow : ∃ δ : ℝ, 0 < δ ∧ ∀ p : P, 0 < d p → δ ≤ d p := by
    by_cases h : positive.Nonempty
    · refine ⟨positive.min' h, (Finset.mem_filter.mp (Finset.min'_mem positive h)).2, ?_⟩
      intro p hp
      exact Finset.min'_le positive (d p) (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, hp⟩)
    · refine ⟨1, by norm_num, ?_⟩
      intro p hp
      exact False.elim (h ⟨d p, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, hp⟩⟩)
  obtain ⟨δ, hδ, hδle⟩ := hlow
  let M : ℝ := 1 + ∑ p : P, d p
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨lo, hlo, _⟩ := exists_mem_Ioc_zpow hδ (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨h, _, hh⟩ := exists_mem_Ico_zpow hM (show (1 : ℝ) < 2 by norm_num)
  refine ⟨⟨lo, max lo (h + 1), le_max_left _ _, ?_, ?_⟩⟩
  · intro i x y hxy
    exact hlo.trans_le (hδle ⟨i, x, y⟩ hxy)
  · intro i x y
    have hd : d ⟨i, x, y⟩ ≤ ∑ p : P, d p := Finset.single_le_sum (f := d)
      (fun p _ => dist_nonneg) (Finset.mem_univ (⟨i, x, y⟩ : P))
    have hm : dist x y ≤ M := by change d ⟨i, x, y⟩ ≤ 1 + ∑ p : P, d p; linarith
    exact hm.trans (hh.le.trans (zpow_le_zpow_right₀ (by norm_num) (le_max_right lo (h + 1))))

def choose [∀ i, Fintype (X i)] : DyadicScales X := Classical.choice exists_scales

abbrev Level (S : DyadicScales X) := ↥(Finset.Icc S.lo S.hi)
def radius (S : DyadicScales X) (j : S.Level) : ℝ := (2 : ℝ) ^ (j : ℤ)
theorem radius_pos (S : DyadicScales X) (j : S.Level) : 0 < S.radius j := zpow_pos (by norm_num) _

def first (S : DyadicScales X) : S.Level := ⟨S.lo, Finset.mem_Icc.mpr ⟨le_rfl, S.ordered⟩⟩
def last (S : DyadicScales X) : S.Level := ⟨S.hi, Finset.mem_Icc.mpr ⟨S.ordered, le_rfl⟩⟩

theorem fine_iff (S : DyadicScales X) (i : Fin k) (x y : X i) : dist x y ≤ S.radius S.first ↔ x = y := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (S.fine i x y (dist_pos.mpr hn))
  · rintro rfl
    exact (dist_self x).trans_le (S.radius_pos S.first).le

theorem radius_mono (S : DyadicScales X) {a b : S.Level} (h : (a : ℤ) ≤ b) : S.radius a ≤ S.radius b :=
  zpow_le_zpow_right₀ (by norm_num) h

theorem twice_radius (j : ℤ) : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
  rw [zpow_add₀ (by norm_num), zpow_one]
  ring

/-- A finite geometric sum is bounded by the next unused dyadic weight,
regardless of gaps in the set of exponents. -/
theorem sum_zpow_le (s : Finset ℤ) (b : ℤ) (h : ∀ j ∈ s, j < b) :
    (∑ j ∈ s, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let a := s.max' hs
      have ha : a ∈ s := Finset.max'_mem s hs
      have hlt : s.erase a ⊂ s := Finset.erase_ssubset ha
      have hi := ih (s.erase a) hlt a (fun j hj => by
        have hj' := Finset.mem_erase.mp hj
        have hja : j ≤ a := Finset.le_max' s j hj'.2
        omega)
      have he : (∑ j ∈ s, (2 : ℝ) ^ j) = (∑ j ∈ s.erase a, (2 : ℝ) ^ j) + (2 : ℝ) ^ a :=
        (Finset.sum_erase_add _ _ ha).symm
      rw [he]
      calc
        _ ≤ 2 * (2 : ℝ) ^ a := by linarith
        _ = (2 : ℝ) ^ (a + 1) := (twice_radius a).symm
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by have := h a ha; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp only [Finset.sum_empty]
      exact (zpow_pos (show (0 : ℝ) < 2 by norm_num) b).le

theorem sum_below_le (s : Finset ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ j ∈ s.filter (fun j => (2 : ℝ) ^ j < δ), (2 : ℝ) ^ j) ≤ 2 * δ := by
  let t := s.filter (fun j => (2 : ℝ) ^ j < δ)
  by_cases ht : t.Nonempty
  · let a := t.max' ht
    have ha : a ∈ t := Finset.max'_mem t ht
    have hlt : (2 : ℝ) ^ a < δ := (Finset.mem_filter.mp ha).2
    have hsum := sum_zpow_le t (a + 1) (fun j hj => by have := Finset.le_max' t j hj; omega)
    rw [twice_radius] at hsum
    exact hsum.trans (by linarith)
  · change (∑ j ∈ t, (2 : ℝ) ^ j) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
    positivity

end DyadicScales
end GeneralizedKServer.UpperBound

module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! The integer (natural-coordinate) supports and exact constants of Lemma 4.1.
Index `n` represents set size `m = n + 1`. No real-valued scales are used. -/

namespace GeneralizedKServer.TowerLowerBound

structure OuterGeometry where
  Y : Finset ℕ
  D : ℕ
  B : ℕ
  h : ℕ
  bounded : ∀ x ∈ Y, x ≤ D
  zero_mem : 0 ∈ Y
  end_mem : D ∈ Y
  one_mem : 1 ∈ Y
  D_pos : 0 < D
  h_pos : 0 < h

def outerGap (g : OuterGeometry) : ℕ := g.D + g.B + 2 * g.h * g.D

theorem outerGap_gt (g : OuterGeometry) : g.D < outerGap g := by
  have := g.D_pos
  have := g.h_pos
  dsimp [outerGap]
  nlinarith

theorem outer_copies_disjoint (g : OuterGeometry) :
    Disjoint g.Y (g.Y.image (outerGap g + ·)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
  have := g.bounded _ hx
  have := outerGap_gt g
  omega

def doubleGeometry (g : OuterGeometry) : OuterGeometry where
  Y := g.Y ∪ g.Y.image (outerGap g + ·)
  D := outerGap g + g.D
  B := g.h * outerGap g + g.B
  h := 2 * g.h
  bounded := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (g.bounded x hx).trans (by omega)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.add_le_add_left (g.bounded y hy) _
  zero_mem := Finset.mem_union_left _ g.zero_mem
  end_mem := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g.D, g.end_mem, rfl⟩)
  one_mem := Finset.mem_union_left _ g.one_mem
  D_pos := by have := g.D_pos; omega
  h_pos := by have := g.h_pos; omega

def outerGeometry : ℕ → OuterGeometry
  | 0 => {
      Y := {0, 1}, D := 1, B := 0, h := 1
      bounded := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
      zero_mem := by simp
      end_mem := by simp
      one_mem := by simp
      D_pos := by decide
      h_pos := by decide }
  | n + 1 => doubleGeometry (outerGeometry n)

theorem doubleGeometry_card (g : OuterGeometry) : (doubleGeometry g).Y.card = 2 * g.Y.card := by
  change (g.Y ∪ g.Y.image (outerGap g + ·)).card = _
  rw [Finset.card_union_of_disjoint (outer_copies_disjoint g),
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  omega

theorem outer_support_card (n : ℕ) : (outerGeometry n).Y.card = 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num [outerGeometry]
  | succ n ih =>
    change (doubleGeometry (outerGeometry n)).Y.card = _
    rw [doubleGeometry_card, ih, Nat.pow_succ]
    omega

theorem outer_comparison_count (n : ℕ) : (outerGeometry n).h = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (outerGeometry n).h = _
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem outer_distance_le (g : OuterGeometry) {x y : ℕ} (hx : x ∈ g.Y) (hy : y ∈ g.Y) :
    Nat.dist x y ≤ g.D := by
  have := g.bounded x hx
  have := g.bounded y hy
  simp only [Nat.dist]
  omega

theorem outer_spacing {x y : ℕ} (hxy : x ≠ y) : 1 ≤ Nat.dist x y := by
  simp only [Nat.dist]
  omega

/-- The diameter and minimum spacing are attained, not just upper/lower bounds. -/
theorem outer_extremal_distances (g : OuterGeometry) :
    Nat.dist 0 g.D = g.D ∧ Nat.dist 0 1 = 1 := by simp [Nat.dist]

theorem outer_diameter_spec (g : OuterGeometry) :
    (∀ x ∈ g.Y, ∀ y ∈ g.Y, Nat.dist x y ≤ g.D) ∧
    ∃ x ∈ g.Y, ∃ y ∈ g.Y, Nat.dist x y = g.D := by
  exact ⟨fun _ hx _ hy => outer_distance_le g hx hy,
    0, g.zero_mem, g.D, g.end_mem, by simp [Nat.dist]⟩

theorem outer_min_spacing_spec (g : OuterGeometry) :
    (∀ x ∈ g.Y, ∀ y ∈ g.Y, x ≠ y → 1 ≤ Nat.dist x y) ∧
    ∃ x ∈ g.Y, ∃ y ∈ g.Y, Nat.dist x y = 1 := by
  exact ⟨fun _ _ _ _ h => outer_spacing h, 0, g.zero_mem, 1, g.one_mem, by decide⟩

def outerAnchor (g : OuterGeometry) (side : Bool) : ℕ := if side then outerGap g else 0

theorem outerAnchor_mem (g : OuterGeometry) (side : Bool) :
    outerAnchor g side ∈ (doubleGeometry g).Y := by
  cases side <;> simp [outerAnchor, doubleGeometry, g.zero_mem]

theorem outer_shift_mem (g : OuterGeometry) (side : Bool) {x : ℕ} (hx : x ∈ g.Y) :
    outerAnchor g side + x ∈ (doubleGeometry g).Y := by
  cases side <;> simp [outerAnchor, doubleGeometry, hx]

theorem outer_shift_ne_inactive (g : OuterGeometry) (side : Bool) {x : ℕ} (hx : x ∈ g.Y) :
    outerAnchor g side + x ≠ outerAnchor g (!side) := by
  have := g.bounded x hx
  have := outerGap_gt g
  cases side <;> simp only [outerAnchor, Bool.false_eq_true, if_false, Bool.not_false,
    if_true, Bool.not_true, Nat.zero_add] <;> omega

/-- Every side switch pays the complete lower-episode overhead. -/
theorem outer_switch_pays (g : OuterGeometry) (side : Bool) {x : ℕ} (hx : x ∈ g.Y) :
    g.B + 2 * g.h * g.D ≤ Nat.dist (outerAnchor g side + x) (outerAnchor g (!side)) := by
  have := g.bounded x hx
  have := outerGap_gt g
  cases side <;> simp only [outerAnchor, Bool.false_eq_true, if_false, Bool.not_false,
    if_true, Bool.not_true, Nat.zero_add, Nat.dist] <;> dsimp [outerGap] at * <;> omega

end GeneralizedKServer.TowerLowerBound

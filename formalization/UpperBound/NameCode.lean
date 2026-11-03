module

public import UpperBound.RadialTarget

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Isometric name-indexed codes with P-1 radial coordinates (GI10--GI12) -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.NameCode
variable {P : ℕ}

def index (j : Fin (P - 1)) : Fin P := ⟨j.val + 1, by have := j.isLt; omega⟩

theorem lower_nonempty (j : Fin (P - 1)) : (Finset.Iio (index j)).Nonempty :=
  ⟨⟨0, by have := j.isLt; omega⟩, by simp [index]⟩

def radius (u : NameMetric P) (j : Fin (P - 1)) : ℝ :=
  (Finset.Iio (index j)).inf' (lower_nonempty j) (fun ℓ => u (index j) ℓ)

theorem radius_nonneg (u : NameMetric P) (j : Fin (P - 1)) : 0 ≤ radius u j :=
  Finset.le_inf' (lower_nonempty j) _ (fun ℓ _ => u.nonneg _ ℓ)

theorem radius_le (u : NameMetric P) (j : Fin (P - 1)) (ℓ : Fin P) (hℓ : ℓ < index j) :
    radius u j ≤ u (index j) ℓ := Finset.inf'_le _ (Finset.mem_Iio.mpr hℓ)

theorem radius_attained (u : NameMetric P) (j : Fin (P - 1)) : ∃ ℓ, ℓ < index j ∧ radius u j = u (index j) ℓ := by
  obtain ⟨ℓ, hℓ, he⟩ := Finset.exists_mem_eq_inf' (lower_nonempty j) (fun ℓ => u (index j) ℓ)
  exact ⟨ℓ, Finset.mem_Iio.mp hℓ, he⟩

def symbol (u : NameMetric P) (j : Fin (P - 1)) : Radial := ⟨⟨radius u j, radius_nonneg u j⟩⟩
def active (u : NameMetric P) (x : Fin P) (j : Fin (P - 1)) : Prop :=
  0 < radius u j ∧ u (index j) x < radius u j
def code (u : NameMetric P) (x : Fin P) : Fin (P - 1) → Radial :=
  fun j => if active u x j then symbol u j else 0

theorem coordinate_bound (u : NameMetric P) (x y : Fin P) (j : Fin (P - 1)) :
    dist (code u x j) (code u y j) ≤ radius u j := by
  unfold code
  split_ifs <;> simp [symbol, radius_nonneg] <;> exact le_rfl

theorem coordinate_equal (u : NameMetric P) (x y : Fin P) (j : Fin (P - 1))
    (h : u x y < radius u j) : code u x j = code u y j := by
  have he : active u x j ↔ active u y j := and_congr_right (fun _ => u.ball_congr h (index j))
  simp only [code, he]

theorem code_le (u : NameMetric P) (x y : Fin P) : dist (code u x) (code u y) ≤ u x y := by
  apply (dist_pi_le_iff (u.nonneg x y)).mpr
  intro j
  by_cases h : u x y < radius u j
  · rw [coordinate_equal u x y j h, dist_self]
    exact u.nonneg x y
  · exact (coordinate_bound u x y j).trans (le_of_not_gt h)

def leader (u : NameMetric P) (x : Fin P) (r : ℝ) (hr : 0 < r) : Fin P :=
  (Finset.univ.filter (fun ℓ => u ℓ x < r)).min' ⟨x, by simp [u.self, hr]⟩

theorem leader_mem (u : NameMetric P) (x : Fin P) (r : ℝ) (hr : 0 < r) : u (leader u x r hr) x < r :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun ℓ => u ℓ x < r))
    (show (Finset.univ.filter (fun ℓ => u ℓ x < r)).Nonempty from ⟨x, by simp [u.self, hr]⟩))).2

theorem leader_le (u : NameMetric P) (x : Fin P) (r : ℝ) (hr : 0 < r) (ℓ : Fin P) (hℓ : u ℓ x < r) :
    leader u x r hr ≤ ℓ := Finset.min'_le (Finset.univ.filter (fun ℓ => u ℓ x < r)) ℓ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩)

/-- Of two distinct strict d-classes, the one with the larger least name
provides a separating coordinate. This avoids an explicit ball-tree object. -/
theorem separator_of_leaders (u : NameMetric P) (x y : Fin P) (hd : 0 < u x y)
    (hl : leader u x (u x y) hd < leader u y (u x y) hd) :
    ∃ j : Fin (P - 1), radius u j = u x y ∧ active u y j ∧ ¬ active u x j := by
  let a := leader u x (u x y) hd
  let b := leader u y (u x y) hd
  have ha : u a x < u x y := leader_mem u x _ hd
  have hb : u b y < u x y := leader_mem u y _ hd
  have hab : a < b := hl
  have hbpos : 0 < b.val := by have : a.val < b.val := hab; omega
  let j : Fin (P - 1) := ⟨b.val - 1, by have := b.isLt; omega⟩
  have hj : index j = b := by apply Fin.ext; dsimp [index, j]; omega
  have hbx : u b x = u x y := by
    have h := u.ball_eq_distance (x := y) (y := x) (z := b) (by simpa only [u.comm y b, u.comm y x] using! hb)
    exact h.trans (u.comm y x)
  have hba : u b a = u x y := by
    have h := u.ball_eq_distance (x := x) (y := b) (z := a) (by simpa only [u.comm x a, u.comm x b, hbx] using! ha)
    rw [u.comm a b, u.comm x b, hbx] at h
    exact h
  have hrlo : u x y ≤ radius u j := by
    apply Finset.le_inf' (lower_nonempty j) _
    intro ℓ hℓ
    rw [hj]
    apply le_of_not_gt
    intro hnear
    have hly : u ℓ y < u x y := (u.triangle ℓ b y).trans_lt
      (max_lt (by simpa only [u.comm ℓ b] using! hnear) hb)
    have hlb := leader_le u y (u x y) hd ℓ hly
    have hlt : ℓ < b := hj ▸ Finset.mem_Iio.mp hℓ
    exact not_lt_of_ge hlb hlt
  have hrhi : radius u j ≤ u x y := by
    have hh := radius_le u j a (by rw [hj]; exact hab)
    simpa only [hj, hba] using! hh
  have hr := le_antisymm hrhi hrlo
  refine ⟨j, hr, ?_, ?_⟩
  · exact ⟨by rw [hr]; exact hd, by rw [hj, hr]; exact hb⟩
  · intro hx
    have hh := hx.2
    rw [hj, hr, hbx] at hh
    exact lt_irrefl _ hh

theorem isometry (u : NameMetric P) (x y : Fin P) : dist (code u x) (code u y) = u x y := by
  apply le_antisymm (code_le u x y)
  by_cases hd : 0 < u x y
  · have hne : leader u x (u x y) hd ≠ leader u y (u x y) hd := by
      intro he
      have hx := leader_mem u x (u x y) hd
      have hy := leader_mem u y (u x y) hd
      rw [← he] at hy
      have hh := u.triangle x (leader u x (u x y) hd) y
      have hx' : u x (leader u x (u x y) hd) < u x y :=
        (u.comm _ _).trans_lt hx
      have ht := max_lt hx' hy
      exact not_lt_of_ge hh ht
    have hsep : ∃ j : Fin (P - 1), radius u j = u x y ∧ (active u x j ∧ ¬ active u y j ∨ active u y j ∧ ¬ active u x j) := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · obtain ⟨j, hr, hy, hx⟩ := separator_of_leaders u x y hd hl
        exact ⟨j, hr, Or.inr ⟨hy, hx⟩⟩
      · have hd' : 0 < u y x := by rw [u.comm y x]; exact hd
        have hl' : leader u y (u y x) hd' < leader u x (u y x) hd' := by simpa only [u.comm y x] using! hl
        obtain ⟨j, hr, hx, hy⟩ := separator_of_leaders u y x hd' hl'
        exact ⟨j, hr.trans (u.comm y x), Or.inl ⟨hx, hy⟩⟩
    obtain ⟨j, hr, hact⟩ := hsep
    have he : dist (code u x j) (code u y j) = u x y := by
      rcases hact with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [code, hx, hy, symbol, hr] <;> rfl
    exact he ▸ dist_le_pi_dist (code u x) (code u y) j
  · exact (le_of_not_gt hd).trans dist_nonneg

end GeneralizedKServer.UpperBound.NameCode

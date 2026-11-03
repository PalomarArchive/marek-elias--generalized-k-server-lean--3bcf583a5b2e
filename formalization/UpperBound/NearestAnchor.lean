module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Nearest-anchor extension (Lemma 3.5)

Tie-breaking depends only on the complete vector of distances to the finite
anchor set. Thus nearby points with identical distance vectors choose the same
anchor. The resulting projection is nonexpansive, even for pseudoultrametrics.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.NearestAnchor
universe u v
variable {T : Type u} [PseudoMetricSpace T] [IsUltrametricDist T]

def argmin (S : Finset T) (hS : S.Nonempty) (v : S → ℝ) : S := by
  letI : Nonempty S := hS.to_subtype
  exact (Finset.univ.exists_min_image v Finset.univ_nonempty).choose

omit [PseudoMetricSpace T] [IsUltrametricDist T] in
private theorem argmin_le (S : Finset T) (hS : S.Nonempty) (v : S → ℝ) (a : S) :
    v (argmin S hS v) ≤ v a := by
  letI : Nonempty S := hS.to_subtype
  exact (Finset.univ.exists_min_image v Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

def nearest (S : Finset T) (hS : S.Nonempty) (t : T) : S := argmin S hS (fun a => dist t a)

omit [IsUltrametricDist T] in
theorem nearest_min (S : Finset T) (hS : S.Nonempty) (t : T) (a : S) :
    dist t (nearest S hS t : T) ≤ dist t a := argmin_le S hS (fun a => dist t a) a

theorem nearest_nonexpansive (S : Finset T) (hS : S.Nonempty) (x y : T) :
    dist (nearest S hS x : T) (nearest S hS y : T) ≤ dist x y := by
  by_cases hn : dist x (nearest S hS x : T) ≤ dist x y
  · have hy : dist y (nearest S hS y : T) ≤ dist x y := calc
      _ ≤ dist y (nearest S hS x : T) := nearest_min S hS y _
      _ ≤ max (dist y x) (dist x (nearest S hS x : T)) := dist_triangle_max _ _ _
      _ ≤ dist x y := max_le (le_of_eq (dist_comm y x)) hn
    calc
      _ ≤ max (dist (nearest S hS x : T) x) (dist x (nearest S hS y : T)) := dist_triangle_max _ _ _
      _ ≤ dist x y := max_le (by simpa only [dist_comm] using! hn)
        ((dist_triangle_max x y _).trans (max_le le_rfl hy))
  · have hvec : (fun a : S => dist x (a : T)) = (fun a : S => dist y (a : T)) := by
      funext a
      have hsmall : dist x y < dist x (a : T) := (lt_of_not_ge hn).trans_le (nearest_min S hS x a)
      apply le_antisymm
      · exact (le_max_iff.mp (dist_triangle_max x y a)).resolve_left (not_le.mpr hsmall)
      · exact (dist_triangle_max y x a).trans (max_le (by simpa only [dist_comm] using! hsmall.le) le_rfl)
    have he : nearest S hS x = nearest S hS y := congrArg (argmin S hS) hvec
    simp only [he, dist_self]
    exact dist_nonneg

/-- Extension uses only assigned values. A common source pseudodistance zero
forces equality of the target values because the target is a metric space. -/
theorem exists_extension {Y : Type v} [MetricSpace Y] (S : Finset T) (hS : S.Nonempty)
    (f : S → Y) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : S, dist (f a) (f b) ≤ L * dist (a : T) b) :
    ∃ g : T → Y, (∀ a : S, g a = f a) ∧
      (∀ x y, dist (g x) (g y) ≤ L * dist x y) ∧ (∀ x, ∃ a : S, g x = f a) := by
  refine ⟨fun x => f (nearest S hS x), ?_, ?_, fun x => ⟨nearest S hS x, rfl⟩⟩
  · intro a
    apply dist_le_zero.mp
    have hz : dist (nearest S hS a : T) a ≤ 0 := by
      simpa only [dist_self, dist_comm] using! nearest_min S hS a a
    exact (hf _ a).trans (by nlinarith)
  · intro x y
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left (nearest_nonexpansive S hS x y) hL)

omit [IsUltrametricDist T] in
theorem exists_extension_empty {Y : Type v} [MetricSpace Y] (base : Y) {L : ℝ} (hL : 0 ≤ L) :
    ∃ g : T → Y, (∀ x y, dist (g x) (g y) ≤ L * dist x y) ∧ ∀ x, g x = base := by
  exact ⟨fun _ => base, fun _ _ => by simpa using! mul_nonneg hL (dist_nonneg : 0 ≤ dist _ _), fun _ => rfl⟩

end GeneralizedKServer.UpperBound.NearestAnchor

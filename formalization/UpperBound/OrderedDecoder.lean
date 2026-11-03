module

public import UpperBound.FixedRadialTarget

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Ordered nearest-code retraction, including points outside the code image -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.OrderedDecoder
variable {P : ℕ} [NeZero P]

def minimizers (v : Fin P → ℝ) : Finset (Fin P) := Finset.univ.filter (fun i => ∀ j, v i ≤ v j)

theorem minimizers_nonempty (v : Fin P → ℝ) : (minimizers v).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩

def argmin (v : Fin P → ℝ) : Fin P := (minimizers v).min' (minimizers_nonempty v)

theorem argmin_le (v : Fin P → ℝ) (j : Fin P) : v (argmin v) ≤ v j :=
  (Finset.mem_filter.mp ((minimizers v).min'_mem (minimizers_nonempty v))).2 j

theorem argmin_first (v : Fin P → ℝ) (j : Fin P) (hj : ∀ i, v j ≤ v i) : argmin v ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

variable {T : Type*} [PseudoMetricSpace T] [IsUltrametricDist T]

def nearest (E : Fin P → T) (p : T) : Fin P := argmin (fun j => dist p (E j))
def retract (E : Fin P → T) (p : T) : T := E (nearest E p)

omit [IsUltrametricDist T] in
theorem nearest_min (E : Fin P → T) (p : T) (j : Fin P) :
    dist p (retract E p) ≤ dist p (E j) := argmin_le (fun i => dist p (E i)) j

theorem nonexpansive (E : Fin P → T) (x y : T) : dist (retract E x) (retract E y) ≤ dist x y := by
  by_cases hn : dist x (retract E x) ≤ dist x y
  · have hy : dist y (retract E y) ≤ dist x y := calc
      _ ≤ dist y (retract E x) := nearest_min E y _
      _ ≤ max (dist y x) (dist x (retract E x)) := dist_triangle_max _ _ _
      _ ≤ dist x y := max_le (le_of_eq (dist_comm y x)) hn
    calc
      _ ≤ max (dist (retract E x) x) (dist x (retract E y)) := dist_triangle_max _ _ _
      _ ≤ dist x y := max_le (by simpa only [dist_comm] using! hn)
        ((dist_triangle_max x y _).trans (max_le le_rfl hy))
  · have hvec : (fun j => dist x (E j)) = (fun j => dist y (E j)) := by
      funext j
      have hsmall : dist x y < dist x (E j) := (lt_of_not_ge hn).trans_le (nearest_min E x j)
      apply le_antisymm
      · exact (le_max_iff.mp (dist_triangle_max x y (E j))).resolve_left (not_le.mpr hsmall)
      · exact (dist_triangle_max y x (E j)).trans
          (max_le (by simpa only [dist_comm] using! hsmall.le) le_rfl)
    have he : nearest E x = nearest E y := congrArg argmin hvec
    simpa only [retract, he, dist_self] using! (dist_nonneg : 0 ≤ dist x y)

theorem temporal (E F : Fin P → T) {R : ℝ} (_hR : 0 ≤ R)
    (h : ∀ j, dist (E j) (F j) ≤ R) (p : T) : dist (retract E p) (retract F p) ≤ R := by
  by_cases hn : dist p (retract E p) ≤ R
  · have hf : dist p (retract F p) ≤ R := calc
      _ ≤ dist p (F (nearest E p)) := nearest_min F p _
      _ ≤ max (dist p (retract E p)) (dist (retract E p) (F (nearest E p))) := dist_triangle_max _ _ _
      _ ≤ R := max_le hn (h _)
    exact (dist_triangle_max (retract E p) p (retract F p)).trans
      (max_le (by simpa only [dist_comm] using! hn) hf)
  · have hvec : (fun j => dist p (E j)) = (fun j => dist p (F j)) := by
      funext j
      have hd : R < dist p (E j) := (lt_of_not_ge hn).trans_le (nearest_min E p j)
      have hp : dist p (E j) ≤ dist p (F j) :=
        (le_max_iff.mp (dist_triangle_max p (F j) (E j))).resolve_right
          (not_le.mpr (by simpa only [dist_comm] using! (h j).trans_lt hd))
      exact le_antisymm hp ((dist_triangle_max p (E j) (F j)).trans (max_le le_rfl ((h j).trans hd.le)))
    have he : nearest E p = nearest F p := congrArg argmin hvec
    simpa only [retract, he] using! h (nearest F p)

theorem paired_retraction (E F : Fin P → T) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ j, dist (E j) (F j) ≤ R) (p q : T) :
    dist (F (nearest E p)) (retract F q) ≤ dist p q + R := by
  have h₁ : dist (F (nearest E p)) (retract F p) ≤ R :=
    (dist_triangle_max _ (retract E p) _).trans
      (max_le (by simpa only [retract, dist_comm] using! h (nearest E p)) (temporal E F hR h p))
  exact (dist_triangle_max _ (retract F p) _).trans
    (max_le (by linarith [dist_nonneg (x := p) (y := q)])
      ((nonexpansive F p q).trans (by linarith)))

variable {X : Type*} [MetricSpace X]

def decode (A : Fin P → X) (E : Fin P → T) (p : T) : X := A (nearest E p)

omit [IsUltrametricDist T] in
theorem decode_code (A : Fin P → X) (E : Fin P → T) {C : ℝ}
    (h : ∀ i j, dist (A i) (A j) ≤ C * dist (E i) (E j)) (j : Fin P) : decode A E (E j) = A j := by
  apply dist_le_zero.mp
  have hz : dist (E (nearest E (E j))) (E j) ≤ 0 := by
    simpa only [dist_self, dist_comm] using! nearest_min E (E j) j
  have he : dist (E (nearest E (E j))) (E j) = 0 := le_antisymm hz dist_nonneg
  simpa only [decode, he, mul_zero] using! h (nearest E (E j)) j

theorem physical_bound (A B : Fin P → X) (E F : Fin P → T) {C R h : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hmove : ∀ j, dist (A j) (B j) ≤ h)
    (hcode : ∀ j, dist (E j) (F j) ≤ R)
    (hphys : ∀ i j, dist (B i) (B j) ≤ C * dist (F i) (F j)) (p q : T) :
    dist (decode A E p) (decode B F q) ≤ h + C * (dist p q + R) := by
  exact (dist_triangle _ (B (nearest E p)) _).trans
    (add_le_add (hmove _) ((hphys _ _).trans
      (mul_le_mul_of_nonneg_left (paired_retraction E F hR hcode p q) hC)))

end GeneralizedKServer.UpperBound.OrderedDecoder

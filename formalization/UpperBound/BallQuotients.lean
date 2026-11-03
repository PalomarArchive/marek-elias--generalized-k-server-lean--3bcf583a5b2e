module

public import UpperBound.CrossFlats

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Infinite closed-ball alphabets

We adjoin countably many isolated symbols directly to every closed-ball
quotient. Quotient maps fix those symbols. This is the manuscript's satellite
extension at every relevant radius below its separation scale, without
introducing an unused real-valued separation parameter. Retraction to any
original point is nonexpansive for every relation used by the hierarchy.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Balls
universe u
variable {X : Type u} [MetricSpace X] [IsUltrametricDist X]

def Related (r : ℝ) : X ⊕ ℕ → X ⊕ ℕ → Prop
  | .inl x, .inl y => dist x y ≤ r
  | .inr m, .inr n => m = n
  | _, _ => False

omit [IsUltrametricDist X] in
theorem related_refl {r : ℝ} (hr : 0 ≤ r) (x : X ⊕ ℕ) : Related r x x := by
  cases x <;> simp [Related, hr]

omit [IsUltrametricDist X] in
theorem related_symm {r : ℝ} {x y : X ⊕ ℕ} (h : Related r x y) : Related r y x := by
  cases x <;> cases y <;> simp_all [Related, dist_comm]

theorem related_trans {r : ℝ} {x y z : X ⊕ ℕ} (hxy : Related r x y) (hyz : Related r y z) :
    Related r x z := by
  cases x <;> cases y <;> cases z <;> simp_all only [Related]
  exact (dist_triangle_max _ _ _).trans (max_le hxy hyz)

omit [IsUltrametricDist X] in
theorem related_mono {r R : ℝ} (hrR : r ≤ R) {x y : X ⊕ ℕ} (h : Related r x y) : Related R x y := by
  cases x <;> cases y <;> simp_all only [Related]
  exact h.trans hrR

omit [IsUltrametricDist X] in
theorem related_zero {x y : X ⊕ ℕ} : Related 0 x y ↔ x = y := by
  cases x <;> cases y <;> simp [Related, dist_le_zero]

def setoid (r : ℝ) (hr : 0 ≤ r) : Setoid (X ⊕ ℕ) where
  r := Related r
  iseqv := ⟨related_refl hr, fun h => related_symm h, fun h h' => related_trans h h'⟩

abbrev Alphabet (X : Type u) [MetricSpace X] [IsUltrametricDist X] (r : ℝ) (hr : 0 ≤ r) :=
  Quotient (setoid (X := X) r hr)

def mk (r : ℝ) (hr : 0 ≤ r) (x : X ⊕ ℕ) : Alphabet X r hr := Quotient.mk _ x

theorem mk_eq {r : ℝ} {hr : 0 ≤ r} {x y : X ⊕ ℕ} : mk r hr x = mk r hr y ↔ Related r x y :=
  Quotient.eq

theorem mk_surjective (r : ℝ) (hr : 0 ≤ r) : Function.Surjective (mk (X := X) r hr) :=
  Quotient.mk_surjective

instance (r : ℝ) (hr : 0 ≤ r) : Infinite (Alphabet X r hr) :=
  Infinite.of_injective (fun n : ℕ => mk r hr (.inr n)) (fun _ _ h => mk_eq.mp h)

def project {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hle : r ≤ R) : Alphabet X r hr → Alphabet X R hR :=
  Quotient.map id (fun _ _ h => related_mono hle h)

@[simp] theorem project_mk {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hle : r ≤ R) (x : X ⊕ ℕ) :
    project hr hR hle (mk r hr x) = mk R hR x := rfl

theorem project_surjective {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hle : r ≤ R) :
    Function.Surjective (project (X := X) hr hR hle) := by
  intro y
  obtain ⟨x, rfl⟩ := mk_surjective R hR y
  exact ⟨mk r hr x, rfl⟩

def retract (base : X) : X ⊕ ℕ → X := Sum.elim id (fun _ => base)

omit [IsUltrametricDist X] in
theorem retract_dist_le (base : X) {r : ℝ} (hr : 0 ≤ r) {x y : X ⊕ ℕ} (h : Related r x y) :
    dist (retract base x) (retract base y) ≤ r := by
  cases x <;> cases y <;> simp_all [Related, retract]

end GeneralizedKServer.UpperBound.Balls

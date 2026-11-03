module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite closed-ball quotients and retained categories -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.FiniteBalls
universe u
variable {X : Type u} [MetricSpace X] [IsUltrametricDist X]

def setoid (r : ℝ) (hr : 0 ≤ r) : Setoid X where
  r x y := dist x y ≤ r
  iseqv := ⟨fun x => by simpa using! hr, fun h => by simpa only [dist_comm] using! h,
    fun h h' => (dist_triangle_max _ _ _).trans (max_le h h')⟩

abbrev Ball (X : Type u) [MetricSpace X] [IsUltrametricDist X] (r : ℝ) (hr : 0 ≤ r) :=
  Quotient (setoid (X := X) r hr)

instance [Fintype X] (r : ℝ) (hr : 0 ≤ r) : Fintype (Ball X r hr) := Fintype.ofFinite _

/-- Keep quotient equality consistent with the abstract finite-category lemmas. -/
instance (priority := 1100) ballDecidableEq (r : ℝ) (hr : 0 ≤ r) : DecidableEq (Ball X r hr) :=
  Classical.typeDecidableEq _

def mk (r : ℝ) (hr : 0 ≤ r) (x : X) : Ball X r hr := Quotient.mk _ x

theorem mk_eq {r : ℝ} {hr : 0 ≤ r} {x y : X} : mk r hr x = mk r hr y ↔ dist x y ≤ r := Quotient.eq

theorem mk_surjective (r : ℝ) (hr : 0 ≤ r) : Function.Surjective (mk (X := X) r hr) :=
  Quotient.mk_surjective

theorem mk_injective {r : ℝ} (hr : 0 ≤ r) (hfine : ∀ x y : X, 0 < dist x y → r < dist x y) :
    Function.Injective (mk (X := X) r hr) := by
  intro x y h
  by_contra hn
  exact (not_lt_of_ge (mk_eq.mp h)) (hfine x y (dist_pos.mpr hn))

def category {r : ℝ} (hr : 0 ≤ r) (S : Finset (Ball X r hr)) (x : X) : Option S :=
  if h : mk r hr x ∈ S then some ⟨mk r hr x, h⟩ else none

theorem category_some_iff {r : ℝ} (hr : 0 ≤ r) (S : Finset (Ball X r hr)) (x : X) (b : S) :
    category hr S x = some b ↔ mk r hr x = b := by
  by_cases h : mk r hr x ∈ S
  · simp [category, h, Subtype.ext_iff]
  · simp only [category, dif_neg h, reduceCtorEq, false_iff]
    exact fun he => h (he ▸ b.property)

theorem category_match_anchor {r : ℝ} (hr : 0 ≤ r) (S : Finset (Ball X r hr))
    {x y a : X} (ha : mk r hr a ∈ S) (hxy : category hr S x = category hr S y) :
    dist x a ≤ r ↔ dist y a ≤ r := by
  let b : S := ⟨mk r hr a, ha⟩
  rw [← mk_eq, ← mk_eq]
  change mk r hr x = b.val ↔ mk r hr y = b.val
  rw [← category_some_iff hr S x b, ← category_some_iff hr S y b, hxy]

theorem category_constant {r : ℝ} (hr : 0 ≤ r) (S : Finset (Ball X r hr))
    (hdiam : ∀ x y : X, dist x y ≤ r) (x y : X) : category hr S x = category hr S y := by
  have he : mk r hr x = mk r hr y := mk_eq.mpr (hdiam x y)
  unfold category
  simp only [he]

end GeneralizedKServer.UpperBound.FiniteBalls

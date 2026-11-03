module

public import UpperBound.PartialMoments

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Projecting joint moments to retained categories and a wildcard -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.RetainedCategories
universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {A : I → Type v} [∀ i, Fintype (A i)]

def category {B : Type*} (S : Finset B) (x : B) : Option S :=
  if h : x ∈ S then some ⟨x, h⟩ else none

def pattern (S : ∀ i, Finset (A i)) (x : ∀ i, A i) : CategoryMoments.Pattern (fun i => S i) :=
  fun i => category (S i) (x i)

def forget (S : ∀ i, Finset (A i)) (p : CategoryMoments.Pattern (fun i => S i)) : PartialMoments.Pin A :=
  fun i => (p i).map Subtype.val

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem forget_nonempty (S : ∀ i, Finset (A i)) {p : CategoryMoments.Pattern (fun i => S i)}
    (hp : p ≠ CategoryMoments.emptyPin) : forget S p ≠ CategoryMoments.emptyPin := by
  intro he
  apply hp
  funext i
  have hi := congrFun he i
  cases hpi : p i <;> simp_all [forget, CategoryMoments.emptyPin]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem pin_category {B : Type*} (S : Finset B) (p : Option S) (x : B) :
    CategoryMoments.pin p (category S x) = CategoryMoments.pin (p.map Subtype.val) (some x) := by
  cases p with
  | none => rfl
  | some a =>
    by_cases hx : x ∈ S
    · simp [category, hx, CategoryMoments.pin, Subtype.ext_iff]
    · have hn : x ≠ a.val := fun h => hx (h ▸ a.property)
      simp [category, hx, CategoryMoments.pin, hn]

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem monomial_pattern (S : ∀ i, Finset (A i)) (p : CategoryMoments.Pattern (fun i => S i))
    (x : ∀ i, A i) :
    CategoryMoments.monomial p (pattern S x) = PartialMoments.indicator (forget S p) x := by
  apply Finset.prod_congr rfl
  intro i _
  exact pin_category (S i) (p i) (x i)

theorem moment_map (S : ∀ i, Finset (A i)) (μ : FiniteLaw (∀ i, A i))
    (p : CategoryMoments.Pattern (fun i => S i)) :
    CategoryMoments.moment (μ.map (pattern S)) p = μ.expect (PartialMoments.indicator (forget S p)) := by
  unfold CategoryMoments.moment
  rw [FiniteLaw.expect_map]
  congr 1
  funext x
  exact monomial_pattern S p x

/-- Correlations between coordinates are preserved by this projection. -/
theorem variation_le (S : ∀ i, Finset (A i)) (μ ν : FiniteLaw (∀ i, A i)) (η : ℝ)
    (h : ∀ p : PartialMoments.NonemptyPin A,
      |μ.expect (PartialMoments.indicator p.val) - ν.expect (PartialMoments.indicator p.val)| ≤ 2 * η) :
    (μ.map (pattern S)).totalVariation (ν.map (pattern S)) ≤
      η * ((∏ i, (1 + 2 * (S i).card : ℝ)) - 1) := by
  have hm (p : CategoryMoments.Pattern (fun i => S i)) (hp : p ≠ CategoryMoments.emptyPin) :
      |CategoryMoments.moment (μ.map (pattern S)) p -
        CategoryMoments.moment (ν.map (pattern S)) p| ≤ 2 * η := by
    rw [moment_map, moment_map]
    exact h ⟨forget S p, forget_nonempty S hp⟩
  simpa only [mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num), Fintype.card_coe] using!
    CategoryMoments.totalVariation_le (μ.map (pattern S)) (ν.map (pattern S)) (2 * η) hm

end GeneralizedKServer.UpperBound.RetainedCategories

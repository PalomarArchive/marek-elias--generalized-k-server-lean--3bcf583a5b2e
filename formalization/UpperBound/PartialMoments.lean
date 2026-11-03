module

public import UpperBound.CategoryMoments
public import UpperBound.ProductCouplings

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # All coordinate-pin indicators at one common scale

Independent fair pin laws are an auxiliary counting device: each coordinate
either remains free or pins its given category. Their product probabilities
are the indicators divided by `2^k`. Tensor variation therefore proves the
dimension-only movement bound, independent of category cardinalities.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.PartialMoments
universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {A : I → Type v} [∀ i, Fintype (A i)]

abbrev Pin (A : I → Type v) := CategoryMoments.Pattern A
abbrev NonemptyPin (A : I → Type v) := {p : Pin A // p ≠ CategoryMoments.emptyPin}

def indicator (p : Pin A) (x : (i : I) → A i) : ℝ :=
  CategoryMoments.monomial p (fun i => some (x i))

def pinLaw {B : Type*} [Fintype B] (x : B) : FiniteLaw (Option B) :=
  (FiniteLaw.pure none).mix (FiniteLaw.pure (some x)) (1 / 2) (by norm_num) (by norm_num)

theorem pinLaw_apply {B : Type*} [Fintype B] (x : B) (p : Option B) :
    pinLaw x p = (1 / 2 : ℝ) * CategoryMoments.pin p (some x) := by
  cases p with
  | none => norm_num [pinLaw, FiniteLaw.mix, FiniteLaw.pure, CategoryMoments.pin]
  | some a =>
    by_cases ha : a = x <;> norm_num [pinLaw, FiniteLaw.mix, FiniteLaw.pure, CategoryMoments.pin, ha, eq_comm] <;> simp

theorem pinLaw_variation {B : Type*} [Fintype B] (x y : B) :
    (pinLaw x).totalVariation (pinLaw y) = if x = y then 0 else 1 / 2 := by
  by_cases hxy : x = y
  · subst y
    simp [FiniteLaw.totalVariation]
  · have hs (a : B) : |pinLaw x (some a) - pinLaw y (some a)| =
        (if a = x then (1 / 2 : ℝ) else 0) + (if a = y then 1 / 2 else 0) := by
      by_cases hx : a = x <;> by_cases hy : a = y <;>
        simp_all [pinLaw_apply, CategoryMoments.pin, eq_comm]
    rw [if_neg hxy, FiniteLaw.totalVariation, Fintype.sum_option]
    simp_rw [hs]
    norm_num [pinLaw_apply, CategoryMoments.pin, Finset.sum_add_distrib]

theorem pi_pinLaw_apply (x : (i : I) → A i) (p : Pin A) :
    FiniteLaw.pi (fun i => pinLaw (x i)) p = (1 / 2 : ℝ) ^ Fintype.card I * indicator p x := by
  simp only [FiniteLaw.pi_apply, pinLaw_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem indicator_zero_or_one (p : Pin A) (x : (i : I) → A i) : indicator p x = 0 ∨ indicator p x = 1 := by
  have h (i : I) : CategoryMoments.pin (p i) (some (x i)) = 0 ∨ CategoryMoments.pin (p i) (some (x i)) = 1 := by
    cases p i with
    | none => simp [CategoryMoments.pin]
    | some a => simp only [CategoryMoments.pin]; split <;> simp
  by_cases hz : ∃ i, CategoryMoments.pin (p i) (some (x i)) = 0
  · obtain ⟨i, hi⟩ := hz
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · right
    apply Finset.prod_eq_one
    intro i _
    exact (h i).resolve_left (fun hi => hz ⟨i, hi⟩)

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem indicator_nonneg (p : Pin A) (x : (i : I) → A i) : 0 ≤ indicator p x := by
  rcases indicator_zero_or_one p x with h | h <;> simp [h]

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem indicator_le_one (p : Pin A) (x : (i : I) → A i) : indicator p x ≤ 1 := by
  rcases indicator_zero_or_one p x with h | h <;> simp [h]

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem indicator_empty (x : (i : I) → A i) : indicator CategoryMoments.emptyPin x = 1 :=
  CategoryMoments.monomial_empty _

theorem sum_indicator (x : (i : I) → A i) : ∑ p : Pin A, indicator p x = (2 : ℝ) ^ Fintype.card I := by
  unfold indicator CategoryMoments.monomial
  rw [← Fintype.prod_sum (fun i p => CategoryMoments.pin p (some (x i)))]
  have h (i : I) : (∑ p : Option (A i), CategoryMoments.pin p (some (x i))) = 2 := by
    simp [Fintype.sum_option, CategoryMoments.pin]
    norm_num
  simp only [h, Finset.prod_const, Finset.card_univ]

/-- Sharp dimension factor at one scale: there is no factor for the number of
balls in any coordinate. -/
theorem indicator_movement (x y : (i : I) → A i) :
    (∑ p : Pin A, |indicator p x - indicator p y|) ≤
      (2 : ℝ) ^ Fintype.card I * ∑ i, if x i = y i then (0 : ℝ) else 1 := by
  have h := totalVariation_pi_le (fun i => pinLaw (x i)) (fun i => pinLaw (y i))
  have he : (FiniteLaw.pi (fun i => pinLaw (x i))).totalVariation (FiniteLaw.pi (fun i => pinLaw (y i))) =
      (1 / 2 : ℝ) ^ Fintype.card I / 2 * ∑ p : Pin A, |indicator p x - indicator p y| := by
    unfold FiniteLaw.totalVariation
    simp only [pi_pinLaw_apply, ← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2) ^ Fintype.card I by positivity)]
    rw [← Finset.mul_sum]
    ring
  rw [he] at h
  simp_rw [pinLaw_variation] at h
  have half (i : I) : (if x i = y i then (0 : ℝ) else 1 / 2) =
      (1 / 2 : ℝ) * (if x i = y i then (0 : ℝ) else 1) := by split <;> ring
  simp_rw [half] at h
  rw [← Finset.mul_sum] at h
  have hs := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * 2 ^ Fintype.card I by positivity)
  have hp : (2 : ℝ) ^ Fintype.card I * (1 / 2 : ℝ) ^ Fintype.card I = 1 := by
    rw [← mul_pow]; norm_num
  have heq (s : ℝ) : (2 * (2 : ℝ) ^ Fintype.card I) * ((1 / 2 : ℝ) ^ Fintype.card I / 2 * s) = s := by
    calc
      _ = ((2 : ℝ) ^ Fintype.card I * (1 / 2 : ℝ) ^ Fintype.card I) * s := by ring
      _ = s := by rw [hp, one_mul]
  rw [heq] at hs
  nlinarith

theorem sum_nonempty (g : Pin A → ℝ) :
    (∑ p : NonemptyPin A, g p) = (∑ p : Pin A, g p) - g CategoryMoments.emptyPin := by
  rw [← Finset.sum_subtype (Finset.univ.erase CategoryMoments.emptyPin)
    (fun p : Pin A => by simp) g]
  exact Finset.sum_erase_eq_sub (Finset.mem_univ _)

theorem sum_nonempty_indicator (x : (i : I) → A i) :
    (∑ p : NonemptyPin A, indicator p x) = (2 : ℝ) ^ Fintype.card I - 1 := by
  rw [sum_nonempty (fun p : Pin A => indicator p x), sum_indicator, indicator_empty]

theorem nonempty_indicator_movement (x y : (i : I) → A i) :
    (∑ p : NonemptyPin A, |indicator p x - indicator p y|) ≤
      (2 : ℝ) ^ Fintype.card I * ∑ i, if x i = y i then (0 : ℝ) else 1 := by
  rw [sum_nonempty (fun p : Pin A => |indicator p x - indicator p y|), indicator_empty, indicator_empty, sub_self, abs_zero, sub_zero]
  exact indicator_movement x y

end GeneralizedKServer.UpperBound.PartialMoments

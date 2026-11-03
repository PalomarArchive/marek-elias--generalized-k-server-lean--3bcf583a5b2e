module

public import UpperBound.MaximalCoupling
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Wildcard category expansion (Lemma 4.1)

`none` is the wildcard in a category pattern and the constant monomial in a
moment index. The coefficient matrix expands each wildcard indicator as one
minus the sum of the retained indicators. The constant moment cancels between
normalized laws; the remaining absolute coefficient sum is exactly
`∏ i, (1 + 2 * card (A i)) - 1`.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.CategoryMoments
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type v} [∀ i, Fintype (A i)]

abbrev Pattern (A : ι → Type v) := (i : ι) → Option (A i)

def pin {B : Type*} (p x : Option B) : ℝ :=
  match p with
  | none => 1
  | some a => if x = some a then 1 else 0

def coeff {B : Type*} (v p : Option B) : ℝ :=
  match v, p with
  | none, none => 1
  | none, some _ => -1
  | some _, none => 0
  | some a, some b => if a = b then 1 else 0

def monomial (p x : Pattern A) : ℝ := ∏ i, pin (p i) (x i)
def coefficient (v p : Pattern A) : ℝ := ∏ i, coeff (v i) (p i)
def moment (μ : FiniteLaw (Pattern A)) (p : Pattern A) : ℝ := μ.expect (monomial p)
def emptyPin : Pattern A := fun _ => none

private theorem one_coordinate {B : Type*} [Fintype B] (v x : Option B) :
    (if x = v then (1 : ℝ) else 0) = ∑ p, coeff v p * pin p x := by
  cases v <;> cases x <;>
    simp [Fintype.sum_option, coeff, pin, eq_comm]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem monomial_empty (x : Pattern A) : monomial emptyPin x = 1 := by
  simp [monomial, emptyPin, pin]

theorem moment_empty (μ : FiniteLaw (Pattern A)) : moment μ emptyPin = 1 := by
  simp only [moment, FiniteLaw.expect, monomial_empty, mul_one, FiniteLaw.total]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
private theorem indicator_product (v x : Pattern A) :
    (if x = v then (1 : ℝ) else 0) = ∏ i, if x i = v i then (1 : ℝ) else 0 := by
  by_cases h : x = v
  · simp [h]
  · rw [if_neg h]
    symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem indicator_expansion (v x : Pattern A) :
    (if x = v then (1 : ℝ) else 0) = ∑ p, coefficient v p * monomial p x := by
  rw [indicator_product]
  simp_rw [one_coordinate]
  rw [Fintype.prod_sum]
  simp only [coefficient, monomial, Finset.prod_mul_distrib]

theorem law_expansion (μ : FiniteLaw (Pattern A)) (v : Pattern A) :
    μ v = ∑ p, coefficient v p * moment μ p := by
  calc
    _ = μ.expect (fun x => if x = v then 1 else 0) := by
      simp [FiniteLaw.expect, mul_ite]
    _ = μ.expect (fun x => ∑ p, coefficient v p * monomial p x) := by
      congr 1
      funext x
      exact indicator_expansion v x
    _ = _ := by rw [FiniteLaw.expect_sum]; simp only [FiniteLaw.expect_mul, moment]

private theorem row_abs_sum {B : Type*} [Fintype B] (v : Option B) :
    ∑ p, |coeff v p| = if v = none then 1 + (Fintype.card B : ℝ) else 1 := by
  cases v <;> simp [Fintype.sum_option, coeff, apply_ite abs]

private theorem matrix_abs_sum {B : Type*} [Fintype B] :
    ∑ v : Option B, ∑ p : Option B, |coeff v p| = 1 + 2 * (Fintype.card B : ℝ) := by
  simp_rw [row_abs_sum]
  simp only [Fintype.sum_option]
  simp only [Option.some_ne_none, if_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, reduceIte]
  ring

theorem coefficient_abs_sum :
    ∑ v : Pattern A, ∑ p : Pattern A, |coefficient v p| =
      ∏ i, (1 + 2 * (Fintype.card (A i) : ℝ)) := by
  simp only [coefficient, Finset.abs_prod]
  calc
    _ = ∑ v : Pattern A, ∏ i, ∑ p : Option (A i), |coeff (v i) p| := by
      apply Finset.sum_congr rfl
      intro v _
      exact (Fintype.prod_sum (fun i p => |coeff (v i) p|)).symm
    _ = ∏ i, ∑ v : Option (A i), ∑ p : Option (A i), |coeff v p| :=
      (Fintype.prod_sum (fun i v => ∑ p : Option (A i), |coeff v p|)).symm
    _ = _ := by simp only [matrix_abs_sum]

theorem coefficient_empty_sum : ∑ v : Pattern A, |coefficient v emptyPin| = 1 := by
  simp only [coefficient, emptyPin, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun i (v : Option (A i)) => |coeff v none|)]
  simp [Fintype.sum_option, coeff]

theorem coefficient_nonempty_sum :
    ∑ v : Pattern A, ∑ p : Pattern A, (if p = emptyPin then 0 else |coefficient v p|) =
      (∏ i, (1 + 2 * (Fintype.card (A i) : ℝ))) - 1 := by
  have h (v p : Pattern A) : (if p = emptyPin then (0 : ℝ) else |coefficient v p|) =
      |coefficient v p| - if p = emptyPin then |coefficient v p| else 0 := by
    split <;> simp_all
  simp_rw [h, Finset.sum_sub_distrib]
  have hs (v : Pattern A) : (∑ p : Pattern A, if p = emptyPin then |coefficient v p| else 0) =
      |coefficient v emptyPin| := by
        classical
        simp
  simp only [hs, coefficient_abs_sum, coefficient_empty_sum]

/-- The constant monomial is excluded from the hypotheses and cancels exactly. -/
theorem totalVariation_le (μ ν : FiniteLaw (Pattern A)) (δ : ℝ)
    (hm : ∀ p : Pattern A, p ≠ emptyPin → |moment μ p - moment ν p| ≤ δ) :
    μ.totalVariation ν ≤ δ / 2 * ((∏ i, (1 + 2 * (Fintype.card (A i) : ℝ))) - 1) := by
  have hv (v : Pattern A) : |μ v - ν v| ≤
      δ * ∑ p : Pattern A, if p = emptyPin then 0 else |coefficient v p| := by
    rw [law_expansion μ v, law_expansion ν v, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p : Pattern A, |coefficient v p * moment μ p - coefficient v p * moment ν p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Pattern A, δ * (if p = emptyPin then 0 else |coefficient v p|) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases he : p = emptyPin
        · subst p
          simp [moment_empty]
        · rw [if_neg he, ← mul_sub, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hm p he) (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hh := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Pattern A))) => hv v)
  rw [← Finset.mul_sum, coefficient_nonempty_sum] at hh
  unfold FiniteLaw.totalVariation
  linarith

end GeneralizedKServer.UpperBound.CategoryMoments

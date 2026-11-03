module

public import UpperBound.Coupling

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Maximal coupling and finite total variation -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound

universe u
variable {α : Type u} [Fintype α]

namespace FiniteLaw

def totalVariation (p q : FiniteLaw α) : ℝ := (∑ a, |p a - q a|) / 2
def overlap (p q : FiniteLaw α) : ℝ := ∑ a, min (p a) (q a)

theorem overlap_le_one (p q : FiniteLaw α) : p.overlap q ≤ 1 := by
  rw [← p.total]
  exact Finset.sum_le_sum fun a _ => min_le_left _ _

theorem totalVariation_eq (p q : FiniteLaw α) : p.totalVariation q = 1 - p.overlap q := by
  have h (a : α) : |p a - q a| = p a + q a - 2 * min (p a) (q a) := by
    by_cases h : p a ≤ q a
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · have h' := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]; ring
  unfold totalVariation overlap
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p.total, q.total]
  ring

end FiniteLaw

namespace Coupling

def remainder (p q : FiniteLaw α) : ℝ := 1 - p.overlap q
def leftRest (p q : FiniteLaw α) (a : α) : ℝ := p a - min (p a) (q a)
def rightRest (p q : FiniteLaw α) (a : α) : ℝ := q a - min (p a) (q a)

theorem leftRest_nonneg (p q : FiniteLaw α) (a : α) : 0 ≤ leftRest p q a :=
  sub_nonneg.mpr (min_le_left _ _)

theorem rightRest_nonneg (p q : FiniteLaw α) (a : α) : 0 ≤ rightRest p q a :=
  sub_nonneg.mpr (min_le_right _ _)

theorem leftRest_sum (p q : FiniteLaw α) : ∑ a, leftRest p q a = remainder p q := by
  simp [leftRest, remainder, FiniteLaw.overlap, Finset.sum_sub_distrib, p.total]

theorem rightRest_sum (p q : FiniteLaw α) : ∑ a, rightRest p q a = remainder p q := by
  simp [rightRest, remainder, FiniteLaw.overlap, Finset.sum_sub_distrib, q.total]

theorem leftRest_zero (p q : FiniteLaw α) (h : remainder p q = 0) (a : α) :
    leftRest p q a = 0 := by
  have hle : leftRest p q a ≤ ∑ b, leftRest p q b :=
    Finset.single_le_sum (fun b _ => leftRest_nonneg p q b) (Finset.mem_univ a)
  rw [leftRest_sum, h] at hle
  exact le_antisymm hle (leftRest_nonneg p q a)

theorem rightRest_zero (p q : FiniteLaw α) (h : remainder p q = 0) (a : α) :
    rightRest p q a = 0 := by
  have hle : rightRest p q a ≤ ∑ b, rightRest p q b :=
    Finset.single_le_sum (fun b _ => rightRest_nonneg p q b) (Finset.mem_univ a)
  rw [rightRest_sum, h] at hle
  exact le_antisymm hle (rightRest_nonneg p q a)

def maximalMatrix (p q : FiniteLaw α) (a b : α) : ℝ :=
  (if a = b then min (p a) (q a) else 0) + leftRest p q a * rightRest p q b / remainder p q

theorem maximalMatrix_nonneg (p q : FiniteLaw α) (a b : α) : 0 ≤ maximalMatrix p q a b := by
  apply add_nonneg
  · split
    · exact le_min (p.nonneg a) (q.nonneg a)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (leftRest_nonneg p q a) (rightRest_nonneg p q b))
      (sub_nonneg.mpr (p.overlap_le_one q))

theorem maximalMatrix_row (p q : FiniteLaw α) (a : α) : ∑ b, maximalMatrix p q a b = p a := by
  unfold maximalMatrix
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, rightRest_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : remainder p q = 0
  · have hz := leftRest_zero p q h a
    simp only [h, mul_zero, zero_div, add_zero]
    unfold leftRest at hz
    linarith
  · rw [mul_div_cancel_right₀ _ h]
    unfold leftRest
    ring

theorem maximalMatrix_col (p q : FiniteLaw α) (b : α) : ∑ a, maximalMatrix p q a b = q b := by
  unfold maximalMatrix
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, leftRest_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : remainder p q = 0
  · have hz := rightRest_zero p q h b
    simp only [h, zero_mul, zero_div, add_zero]
    unfold rightRest at hz
    linarith
  · rw [mul_div_cancel_left₀ _ h]
    unfold rightRest
    ring

/-- Diagonal common mass plus a product coupling of the disjoint residuals. -/
def maximal (p q : FiniteLaw α) : Coupling p q :=
  ofMatrix (maximalMatrix p q) (maximalMatrix_nonneg p q) (maximalMatrix_row p q) (maximalMatrix_col p q)

theorem maximal_diagonal (p q : FiniteLaw α) (a : α) : maximal p q a a = min (p a) (q a) := by
  change maximalMatrix p q a a = _
  have hzero : leftRest p q a * rightRest p q a = 0 := by
    by_cases h : p a ≤ q a
    · simp [leftRest, min_eq_left h]
    · simp [rightRest, min_eq_right (le_of_not_ge h)]
  simp [maximalMatrix, hzero]

theorem diagonal_mass (G : Coupling (α := α) (β := α) p q) :
    G.joint.mass (fun ab => ab.1 = ab.2) = ∑ a, G a a := by
  simp [FiniteLaw.mass, Fintype.sum_prod_type]

theorem maximal_mismatch (p q : FiniteLaw α) :
    (maximal p q).joint.mass (fun ab => ab.1 ≠ ab.2) = p.totalVariation q := by
  rw [FiniteLaw.mass_compl, diagonal_mass]
  simp only [maximal_diagonal]
  exact (p.totalVariation_eq q).symm

theorem totalVariation_le_mismatch {p q : FiniteLaw α} (G : Coupling p q) :
    p.totalVariation q ≤ G.joint.mass (fun ab => ab.1 ≠ ab.2) := by
  rw [FiniteLaw.mass_compl, diagonal_mass, FiniteLaw.totalVariation_eq]
  apply sub_le_sub_left
  exact Finset.sum_le_sum fun a _ => le_min (G.le_left a a) (G.le_right a a)

end Coupling

theorem totalVariation_nonneg (p q : FiniteLaw α) : 0 ≤ p.totalVariation q := by
  rw [← Coupling.maximal_mismatch]
  exact FiniteLaw.mass_nonneg _ _

theorem totalVariation_le_one (p q : FiniteLaw α) : p.totalVariation q ≤ 1 := by
  rw [← Coupling.maximal_mismatch]
  exact FiniteLaw.mass_le_one _ _

end GeneralizedKServer.UpperBound

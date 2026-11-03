module

public import UpperBound.PoolKernel

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Total variation of normalized nonnegative weights -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw
variable {I : Type*} [Fintype I]

theorem normalized_variation (p q : FiniteLaw I) (u v : I → ℝ)
    (hU : 0 < ∑ i, u i) (hV : 0 < ∑ i, v i)
    (hp : ∀ i, p i = u i / ∑ j, u j) (hq : ∀ i, q i = v i / ∑ j, v j) :
    p.totalVariation q ≤ (∑ i, |u i - v i|) / ∑ i, u i := by
  let U := ∑ i, u i
  let V := ∑ i, v i
  have hi (i : I) : |p i - q i| ≤ |u i - v i| / U + q i * (|V - U| / U) := by
    have he : p i - q i = (u i - v i) / U + q i * ((V - U) / U) := by
      rw [hp, hq]
      change u i / U - v i / V = (u i - v i) / U + (v i / V) * ((V - U) / U)
      field_simp [show U ≠ 0 from hU.ne', show V ≠ 0 from hV.ne']
      ring
    rw [he]
    calc
      _ ≤ |(u i - v i) / U| + |q i * ((V - U) / U)| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_mul, abs_div, abs_of_pos hU, abs_of_nonneg (q.nonneg i)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hi i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, q.total, one_mul] at hs
  have hd : |V - U| ≤ ∑ i, |u i - v i| := by
    rw [abs_sub_comm]
    change |(∑ i, u i) - ∑ i, v i| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hh := div_le_div_of_nonneg_right hd hU.le
  unfold totalVariation
  linarith

end FiniteLaw

namespace Coupling
variable {I X : Type*} [Fintype I] [Fintype X] [MetricSpace X]

theorem support_left {p q : FiniteLaw I} (G : Coupling p q) (i j : I) (h : G i j ≠ 0) : p i ≠ 0 := by
  intro hp
  have hh := G.le_left i j
  rw [hp] at hh
  exact h (le_antisymm hh (G.nonneg i j))

theorem support_right {p q : FiniteLaw I} (G : Coupling p q) (i j : I) (h : G i j ≠ 0) : q j ≠ 0 := by
  intro hq
  have hh := G.le_right i j
  rw [hq] at hh
  exact h (le_antisymm hh (G.nonneg i j))

theorem maximal_named_cost (p q : FiniteLaw I) (A B : I → X) (h D : ℝ)
    (h0 : 0 ≤ h) (hh : ∀ i, dist (A i) (B i) ≤ h)
    (hD : ∀ i j, p i ≠ 0 → q j ≠ 0 → dist (A i) (B j) ≤ D) :
    ((maximal p q).map A B).cost dist ≤ h + D * p.totalVariation q := by
  rw [cost_map]
  let G := maximal p q
  have hb : G.joint.expect (fun ij => dist (A ij.1) (B ij.2)) ≤
      G.joint.expect (fun ij => h + D * (if ij.1 ≠ ij.2 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro ij _
    by_cases hz : G ij.1 ij.2 = 0
    · change G ij.1 ij.2 * _ ≤ G ij.1 ij.2 * _
      simp [hz]
    · apply mul_le_mul_of_nonneg_left _ (G.nonneg _ _)
      by_cases he : ij.1 = ij.2
      · simp only [he, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero]
        exact hh _
      · simp only [he, ne_eq, not_false_eq_true, if_true, mul_one]
        have hd := hD _ _ (support_left G _ _ hz) (support_right G _ _ hz)
        linarith
  have he : G.joint.expect (fun ij => h + D * (if ij.1 ≠ ij.2 then 1 else 0)) =
      h + D * p.totalVariation q := by
    rw [FiniteLaw.expect_add, FiniteLaw.expect_const, FiniteLaw.expect_mul]
    apply congrArg (fun r => h + D * r)
    calc
      _ = G.joint.mass (fun ij => ij.1 ≠ ij.2) := by
        unfold FiniteLaw.expect FiniteLaw.mass
        apply Finset.sum_congr rfl
        intro ij _
        by_cases he : ij.1 = ij.2 <;> simp [he]
      _ = _ := maximal_mismatch p q
  exact hb.trans_eq he

end Coupling
end GeneralizedKServer.UpperBound

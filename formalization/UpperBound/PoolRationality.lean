module

public import UpperBound.PoolKernel

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The retraction probabilities are rational when the distances are rational -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PoolKernel
variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X] [Fintype X]

theorem law_mem_subfield (K : Subfield ℝ) (hd : ∀ x y : X, dist x y ∈ K)
    (A : Fin P → X) (x z : X) : law A x z ∈ K := by
  have hr : radius A x ∈ K := hd _ _
  have hw (j : Fin P) : weight A x j ∈ K := by
    unfold weight
    rcases le_total 0 (2 * radius A x - dist x (A j)) with h | h
    · rw [max_eq_right h]
      exact K.sub_mem (K.mul_mem (natCast_mem K 2) hr) (hd _ _)
    · rw [max_eq_left h]; exact K.zero_mem
  have hs : weightSum A x ∈ K := K.sum_mem (fun j _ => hw j)
  unfold law
  split
  · change (∑ j, if A j = z then weight A x j / weightSum A x else 0) ∈ K
    apply K.sum_mem
    intro j _
    split
    · exact K.div_mem (hw j) hs
    · exact K.zero_mem
  · change (if z = x then (1 : ℝ) else 0) ∈ K
    split
    · exact K.one_mem
    · exact K.zero_mem

theorem law_rational (hd : ∀ x y : X, ∃ q : ℚ, (q : ℝ) = dist x y)
    (A : Fin P → X) (x z : X) : ∃ q : ℚ, (q : ℝ) = law A x z :=
  (RingHom.mem_fieldRange).mp (law_mem_subfield (Rat.castHom ℝ).fieldRange hd A x z)

end GeneralizedKServer.UpperBound.PoolKernel

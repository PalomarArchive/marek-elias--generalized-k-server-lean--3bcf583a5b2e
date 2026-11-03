module

public import UpperBound.FiniteLaw

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Products, expectations of sums, and finite event bounds -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.FiniteLaw

universe u v w
variable {α : Type u} {β : Type v} {ι : Type w}
variable [Fintype α] [Fintype β] [Fintype ι]

theorem expect_sum (p : FiniteLaw α) (f : ι → α → ℝ) :
    p.expect (fun a => ∑ i, f i a) = ∑ i, p.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem mass_map (p : FiniteLaw α) (f : α → β) (E : β → Prop) :
    (p.map f).mass E = p.mass (fun a => E (f a)) := by
  rw [mass_eq_expect, expect_map, mass_eq_expect]

theorem mass_bind (p : FiniteLaw α) (K : α → FiniteLaw β) (E : β → Prop) :
    (p.bind K).mass E = p.expect (fun a => (K a).mass E) := by
  simp only [mass_eq_expect, expect_bind]

theorem mass_mono (p : FiniteLaw α) {E F : α → Prop} (h : ∀ a, E a → F a) : p.mass E ≤ p.mass F := by
  apply Finset.sum_le_sum
  intro a _
  by_cases he : E a <;> by_cases hf : F a <;> simp_all [p.nonneg]

theorem mass_union_le (p : FiniteLaw α) (E : ι → α → Prop) :
    p.mass (fun a => ∃ i, E i a) ≤ ∑ i, p.mass (E i) := by
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases h : ∃ i, E i a
  · obtain ⟨i, hi⟩ := h
    rw [if_pos ⟨i, hi⟩]
    have hle := Finset.single_le_sum (f := fun j => if E j a then p a else 0)
      (fun j _ => by by_cases hj : E j a <;> simp [hj, p.nonneg]) (Finset.mem_univ i)
    simpa only [if_pos hi] using! hle
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => by by_cases hi : E i a <;> simp [hi, p.nonneg]

theorem exists_of_mass_pos (p : FiniteLaw α) (E : α → Prop) (h : 0 < p.mass E) :
    ∃ a, E a ∧ 0 < p a := by
  by_contra hn
  have hz : p.mass E = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : E a
    · have hpa : p a = 0 := le_antisymm (le_of_not_gt (fun hp => hn ⟨a, ha, hp⟩)) (p.nonneg a)
      simp [ha, hpa]
    · simp [ha]
  linarith

section Pi
variable [DecidableEq ι] {A : ι → Type u} [∀ i, Fintype (A i)]

/-- Independent product of any finite dependent family. Independence is explicit;
general configuration laws are not replaced by this product of their marginals. -/
def pi (p : ∀ i, FiniteLaw (A i)) : FiniteLaw ((i : ι) → A i) where
  prob x := ∏ i, p i (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg _
  total := by rw [← Fintype.prod_sum]; simp only [FiniteLaw.total, Finset.prod_const_one]

theorem expect_pi_prod (p : ∀ i, FiniteLaw (A i)) (f : ∀ i, A i → ℝ) :
    (pi p).expect (fun x => ∏ i, f i (x i)) = ∏ i, (p i).expect (f i) := by
  change (∑ x : ∀ i, A i, (∏ i, p i (x i)) * ∏ i, f i (x i)) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => p i a * f i a)).symm

theorem pi_marginal (p : ∀ i, FiniteLaw (A i)) (i : ι) : (pi p).map (fun x => x i) = p i := by
  apply ext_expect
  intro f
  rw [expect_map]
  let g : ∀ j, A j → ℝ := Function.update (fun _ _ => 1) i f
  have hpoint (x : ∀ j, A j) : (∏ j, g j (x j)) = f (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g, Function.update_of_ne hji]
    · simp
  have hprod : (∏ j, (p j).expect (g j)) = (p i).expect f := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji; simp [g, Function.update_of_ne hji]
    · simp
  have h := expect_pi_prod p g
  simpa only [hpoint, hprod] using! h

end Pi
end GeneralizedKServer.UpperBound.FiniteLaw

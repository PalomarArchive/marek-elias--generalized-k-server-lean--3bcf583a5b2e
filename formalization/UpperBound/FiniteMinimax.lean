module

public import UpperBound.FiniteLaw

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite minimax by minimizing the squared positive part

No differentiability or linear-programming oracle is used. The compact domain
is the simplex of row probabilities, and the directional decrease is algebraic.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.FiniteMinimax

theorem positive_square_step (a b : ℝ) :
    max (a + b) 0 ^ 2 ≤ max a 0 ^ 2 + 2 * max a 0 * b + b ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hab : 0 ≤ a + b
  · rw [max_eq_left ha, max_eq_left hab]; nlinarith
  · rw [max_eq_left ha, max_eq_right (le_of_not_ge hab)]; nlinarith [sq_nonneg (a + b)]
  · rw [max_eq_right (le_of_not_ge ha), max_eq_left hab]
    have hb : 0 ≤ b := by linarith
    nlinarith
  · rw [max_eq_right (le_of_not_ge ha), max_eq_right (le_of_not_ge hab)]
    nlinarith [sq_nonneg b]

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

def value (r : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ := ∑ i, p i * r i j
def objective (r : I → J → ℝ) (p : I → ℝ) : ℝ := ∑ j, max (value r p j) 0 ^ 2

omit [Nonempty I] [Fintype J] in
theorem value_mix (r : I → J → ℝ) (p : FiniteLaw I) (a : I) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (j : J) :
    value r ((FiniteLaw.pure a).mix p t ht ht1) j = value r p j + t * (r a j - value r p j) := by
  change ((FiniteLaw.pure a).mix p t ht ht1).expect (fun i => r i j) = _
  rw [FiniteLaw.expect_mix, FiniteLaw.expect_pure]
  change t * r a j + (1 - t) * value r p j = _
  ring

/-- A distribution on rows, fixed independently of the eventual column. -/
theorem exists_law (r : I → J → ℝ)
    (h : ∀ q : FiniteLaw J, ∃ i, q.expect (r i) ≤ 0) :
    ∃ p : FiniteLaw I, ∀ j, p.expect (fun i => r i j) ≤ 0 := by
  have hne : (stdSimplex ℝ I).Nonempty := by
    let i : I := Classical.choice inferInstance
    exact ⟨(FiniteLaw.pure i), (FiniteLaw.pure i).nonneg, (FiniteLaw.pure i).total⟩
  have hcont : Continuous (objective r) := by unfold objective value; fun_prop
  obtain ⟨w, hw, hmin⟩ := (isCompact_stdSimplex ℝ I).exists_isMinOn hne hcont.continuousOn
  let p : FiniteLaw I := ⟨w, hw.1, hw.2⟩
  refine ⟨p, ?_⟩
  intro j
  by_contra hj
  have hvj : 0 < value r p j := lt_of_not_ge hj
  let F := objective r p
  let z : J → ℝ := fun j => max (value r p j) 0
  let S := ∑ j, z j
  have hz (j : J) : 0 ≤ z j := le_max_right _ _
  have hzj : 0 < z j := lt_of_lt_of_le hvj (le_max_left _ _)
  have hS : 0 < S := hzj.trans_le (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ _))
  have hF : 0 < F := (sq_pos_of_pos hzj).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j))
  let q : FiniteLaw J := {
    prob := fun j => z j / S
    nonneg := fun j => div_nonneg (hz j) hS.le
    total := by rw [← Finset.sum_div]; exact div_self hS.ne' }
  obtain ⟨a, ha⟩ := h q
  have hdot : (∑ j, z j * r a j) ≤ 0 := by
    have he : q.expect (r a) = (∑ j, z j * r a j) / S := by
      simp only [FiniteLaw.expect, q, div_mul_eq_mul_div, Finset.sum_div]
    rw [he] at ha
    simpa only [zero_mul] using! (div_le_iff₀ hS).mp ha
  let d : J → ℝ := fun j => r a j - value r p j
  have hv : (∑ j, z j * value r p j) = F := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [z]
    by_cases hj : 0 ≤ value r p j
    · rw [max_eq_left hj]; ring
    · rw [max_eq_right (le_of_not_ge hj)]; ring
  have hd : (∑ j, z j * d j) ≤ -F := by
    dsimp [d]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hv]
    linarith
  let B := ∑ j, d j ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => sq_nonneg (d j))
  let t := min (1 / 2 : ℝ) (F / (B + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hF (by linarith))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htB : t * B ≤ F := by
    have he := (le_div_iff₀ (show 0 < B + 1 by linarith)).mp (min_le_right (1 / 2 : ℝ) (F / (B + 1)))
    change t * (B + 1) ≤ F at he
    nlinarith
  let p' := (FiniteLaw.pure a).mix p t ht.le ht1
  have hp' : (p' : I → ℝ) ∈ stdSimplex ℝ I := ⟨p'.nonneg, p'.total⟩
  have hlow : F ≤ objective r p' := hmin hp'
  have hup : objective r p' ≤ F + 2 * t * (∑ j, z j * d j) + t ^ 2 * B := by
    calc
      _ ≤ ∑ j, (z j ^ 2 + 2 * z j * (t * d j) + (t * d j) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [show value r p' j = value r p j + t * d j from value_mix r p a t ht.le ht1 j]
        exact positive_square_step _ _
      _ = _ := by
        have he (j : J) : z j ^ 2 + 2 * z j * (t * d j) + (t * d j) ^ 2 =
            z j ^ 2 + 2 * t * (z j * d j) + t ^ 2 * d j ^ 2 := by ring
        simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * t by positivity)
  have hmulB := mul_le_mul_of_nonneg_left htB ht.le
  have hpos := mul_pos ht hF
  nlinarith

end GeneralizedKServer.UpperBound.FiniteMinimax

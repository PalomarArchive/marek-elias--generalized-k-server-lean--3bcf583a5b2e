module

public import UpperBound.FeatureReferences

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite Bernoulli representation of the interval polynomial

The adjacent-ratio polynomial is multiaffine, including its zero-ratio
vertices. It is the expectation of its vertex values under independent finite
Bernoulli laws. No division by a cap occurs at a vertex.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

def bit (b : Bool) : ℝ := if b then 1 else 0
def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FiniteLaw Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  total := by simp

theorem coin_bit (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p h0 h1).expect bit = p := by
  simp [FiniteLaw.expect, coin, bit]

def segment {N : ℕ} (x : Fin N → ℝ) (l b : Fin N) : ℝ :=
  ∏ q, if q = l then 1 - x q else if l < q ∧ q ≤ b then x q else 1

def vertexSegment {N : ℕ} (v : Fin N → Bool) (l b : Fin N) : Prop :=
  v l = false ∧ ∀ q, l < q → q ≤ b → v q = true

theorem segment_vertex {N : ℕ} (v : Fin N → Bool) (l b : Fin N) :
    segment (fun q => bit (v q)) l b = if vertexSegment v l b then 1 else 0 := by
  by_cases hv : vertexSegment v l b
  · rw [if_pos hv]
    apply Finset.prod_eq_one
    intro q _
    by_cases hq : q = l
    · subst q; simp [hv.1, bit]
    · by_cases hqb : l < q ∧ q ≤ b
      · simp [hq, hqb, hv.2 q hqb.1 hqb.2, bit]
      · simp [hq, hqb]
  · rw [if_neg hv]
    by_cases hl : v l = false
    · have hn : ∃ q, l < q ∧ q ≤ b ∧ v q = false := by
        by_contra h
        apply hv
        refine ⟨hl, fun q hq hqb => ?_⟩
        cases he : v q
        · exact (h ⟨q, hq, hqb, he⟩).elim
        · rfl
      obtain ⟨q, hlq, hqb, hq⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [ne_of_gt hlq, hlq, hqb, hq, bit])
    · have he : v l = true := by cases h : v l <;> simp_all
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [he, bit])

theorem segment_expect {N : ℕ} (x : Fin N → ℝ) (h0 : ∀ q, 0 ≤ x q) (h1 : ∀ q, x q ≤ 1)
    (l b : Fin N) :
    (FiniteLaw.pi (fun q => coin (x q) (h0 q) (h1 q))).expect
      (fun v => segment (fun q => bit (v q)) l b) = segment x l b := by
  unfold segment
  rw [FiniteLaw.expect_pi_prod (fun q => coin (x q) (h0 q) (h1 q))
    (fun q v => if q = l then 1 - bit v else if l < q ∧ q ≤ b then bit v else 1)]
  apply Finset.prod_congr rfl
  intro q _
  by_cases hq : q = l
  · simp only [if_pos hq, FiniteLaw.expect_sub, FiniteLaw.expect_const, coin_bit]
  · by_cases hqb : l < q ∧ q ≤ b
    · simp only [if_neg hq, if_pos hqb, coin_bit]
    · simp only [if_neg hq, if_neg hqb, FiniteLaw.expect_const]

def active {M N : ℕ} (a : Fin M → ℕ) (l : Fin N) : Finset (Fin M) :=
  Finset.univ.filter (fun i => l.val < a i)

def polynomial {M N : ℕ} (c : Fin M → ℝ) (α : ℕ → ℝ)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ l, α ((active a l).card - 1) * ∑ i ∈ active a l, c i * segment x l (b i)

theorem polynomial_expect {M N : ℕ} (c : Fin M → ℝ) (α : ℕ → ℝ)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (x : Fin N → ℝ)
    (h0 : ∀ q, 0 ≤ x q) (h1 : ∀ q, x q ≤ 1) :
    (FiniteLaw.pi (fun q => coin (x q) (h0 q) (h1 q))).expect
      (fun v => polynomial c α a b (fun q => bit (v q))) = polynomial c α a b x := by
  unfold polynomial
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [FiniteLaw.expect_mul]
  congr 1
  rw [FiniteLaw.expect_sum_finset]
  simp only [FiniteLaw.expect_mul, segment_expect]

/-- A multiaffine polynomial on the cube is bounded by its Boolean vertices. -/
theorem le_of_vertices {M N : ℕ} (c : Fin M → ℝ) (α : ℕ → ℝ)
    (a : Fin M → ℕ) (b : Fin M → Fin N) (x : Fin N → ℝ)
    (h0 : ∀ q, 0 ≤ x q) (h1 : ∀ q, x q ≤ 1) (C : ℝ)
    (hv : ∀ v : Fin N → Bool, polynomial c α a b (fun q => bit (v q)) ≤ C) :
    polynomial c α a b x ≤ C := by
  rw [← polynomial_expect c α a b x h0 h1]
  exact ((FiniteLaw.pi _).expect_mono hv).trans_eq ((FiniteLaw.pi _).expect_const C)

end GeneralizedKServer.UpperBound.IntervalPolynomial

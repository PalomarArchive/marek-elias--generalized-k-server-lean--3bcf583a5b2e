module

public import UpperBound.PotentialEnvelope

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # An absent heavy point always has a paying named replacement -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PosteriorTracker
open OrderedPotential TrackerWeights

variable {X : Type*} [MetricSpace X] [Fintype X]

def delta {M : ℕ} (A : Fin M → X) (r : X) (i : Fin M) (x : X) : ℝ :=
  potential (Function.update A i r) x - potential A x

omit [Fintype X] in
theorem weighted_increment {M : ℕ} (A : Fin M → X) (r : X)
    (hz : ∀ i, 0 < dist r (A i)) (hm : Monotone (fun i => dist r (A i))) (x : X) :
    (∑ i, alpha i.val / dist r (A i) * delta A r i x) ≤ 4 := by
  let s : Fin M → ℝ := fun j => max 0 (dist x r - dist x (A j))
  have hs (i : Fin M) : s i ≤ dist r (A i) := by
    apply max_le dist_nonneg
    linarith [dist_triangle x (A i) r, dist_comm r (A i)]
  calc
    _ ≤ ∑ i, alpha i.val / dist r (A i) * IntervalPolynomial.rankIntegral alpha s i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (alpha_pos _).le (hz i).le)
      rw [delta, potential_update]
      exact value_update_le_rankIntegral alpha (fun j => (alpha_pos j).le)
        (fun j => dist x (A j)) (fun _ => dist_nonneg) i (dist x r)
    _ ≤ 4 := IntervalPolynomial.reciprocal_rank_envelope _ s hz hm (fun _ => le_max_left _ _) hs

omit [Fintype X] in
theorem weighted_at_inserted {M : ℕ} (A : Fin M → X) (r : X)
    (hz : ∀ i, 0 < dist r (A i)) (hm : Monotone (fun i => dist r (A i))) :
    (∑ i, alpha i.val / dist r (A i) * delta A r i r) ≤ -L M := by
  calc
    _ ≤ ∑ i : Fin M, alpha i.val / dist r (A i) * (-alpha i.val * dist r (A i)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (alpha_pos _).le (hz i).le)
      rw [delta, potential_update, dist_self]
      exact value_insert_zero alpha alpha_antitone _ (fun _ => dist_nonneg) hm i
    _ = -L M := by
      have he (i : Fin M) : alpha i.val / dist r (A i) * (-alpha i.val * dist r (A i)) = -(alpha i.val)^2 := by
        field_simp [(hz i).ne']
      simp only [he, Finset.sum_neg_distrib, L]
      rw [Fin.sum_univ_eq_sum_range (fun n => (alpha n)^2)]

omit [MetricSpace X] in
theorem expect_bound_at (μ : FiniteLaw X) (r : X) (f : X → ℝ) (a b : ℝ)
    (hr : f r ≤ a) (hx : ∀ x, f x ≤ b) :
    μ.expect f ≤ μ r * a + (1 - μ r) * b := by
  calc
    _ ≤ μ.expect (fun x => (if x = r then a - b else 0) + b) := μ.expect_mono (fun x => by
      by_cases h : x = r
      · subst x; simp; linarith
      · simp [h]; exact hx x)
    _ = _ := by
      rw [FiniteLaw.expect_add, FiniteLaw.expect_const]
      simp only [FiniteLaw.expect, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring

theorem paying_sorted {θ : ℝ} (_hθ : 0 < θ) (μ : FiniteLaw X)
    (A : Fin (M θ) → X) (r : X) (hr : θ ≤ μ r)
    (hz : ∀ i, 0 < dist r (A i)) (hm : Monotone (fun i => dist r (A i))) :
    ∃ i, μ.expect (delta A r i) ≤ -gamma θ * dist r (A i) := by
  let f : X → ℝ := fun x => ∑ i, alpha i.val / dist r (A i) * delta A r i x
  have hf := expect_bound_at μ r f (-L (M θ)) 4 (weighted_at_inserted A r hz hm)
    (weighted_increment A r hz hm)
  have hL : 0 ≤ L (M θ) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound : μ.expect f ≤ -denominator θ := by
    unfold denominator
    nlinarith
  have hmass : (∑ i : Fin (M θ), alpha i.val / dist r (A i) * dist r (A i)) = TrackerWeights.A (M θ) := by
    simp only [div_mul_cancel₀ _ (hz _).ne', Fin.sum_univ_eq_sum_range, TrackerWeights.A]
  have hγ : gamma θ * TrackerWeights.A (M θ) = denominator θ := by
    exact div_mul_cancel₀ _ (TrackerWeights.A_pos (M_pos θ)).ne'
  by_contra! hn
  have hpos (i : Fin (M θ)) : 0 < alpha i.val / dist r (A i) *
      (μ.expect (delta A r i) + gamma θ * dist r (A i)) := by
    apply mul_pos (div_pos (alpha_pos _) (hz i))
    linarith [hn i]
  have hs : 0 < ∑ i : Fin (M θ), alpha i.val / dist r (A i) *
      (μ.expect (delta A r i) + gamma θ * dist r (A i)) := by
    apply lt_of_lt_of_le (hpos ⟨0, M_pos θ⟩)
    exact Finset.single_le_sum (fun i _ => (hpos i).le) (Finset.mem_univ _)
  have he : (∑ i : Fin (M θ), alpha i.val / dist r (A i) *
      (μ.expect (delta A r i) + gamma θ * dist r (A i))) = μ.expect f + denominator θ := by
    simp only [f, FiniteLaw.expect_sum, FiniteLaw.expect_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      _ = gamma θ * ∑ i : Fin (M θ), alpha i.val / dist r (A i) * dist r (A i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [hmass, hγ]
  rw [he] at hs
  linarith

theorem paying_replacement {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X)
    (A : Fin (M θ) → X) (r : X) (hr : θ ≤ μ r) (ha : ∀ i, A i ≠ r) :
    ∃ i, μ.expect (potential (Function.update A i r)) + gamma θ * dist (A i) r ≤
      μ.expect (potential A) := by
  let e := Tuple.sort (fun i => dist r (A i))
  have hz (i : Fin (M θ)) : 0 < dist r ((A ∘ e) i) :=
    dist_pos.mpr (Ne.symm (ha (e i)))
  obtain ⟨j, hj⟩ := paying_sorted hθ μ (A ∘ e) r hr hz (Tuple.monotone_sort (fun i => dist r (A i)))
  refine ⟨e j, ?_⟩
  have hupdate : Function.update (A ∘ e) j r = (Function.update A (e j) r) ∘ e := by
    ext i
    by_cases h : i = j
    · subst i; simp
    · have h' : e i ≠ e j := fun hh => h (e.injective hh)
      simp [Function.update_of_ne, h, h']
  have hd : delta (A ∘ e) r j = delta A r (e j) := by
    ext x
    simp only [delta, hupdate, potential_perm]
  rw [hd] at hj
  change μ.expect (fun x => potential (Function.update A (e j) r) x - potential A x) ≤ _ at hj
  rw [FiniteLaw.expect_sub] at hj
  change μ.expect (potential (Function.update A (e j) r)) - μ.expect (potential A) ≤
    -gamma θ * dist r (A (e j)) at hj
  rw [dist_comm r] at hj
  linarith

end GeneralizedKServer.UpperBound.PosteriorTracker

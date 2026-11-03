module

public import UpperBound.IntervalGrid

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The finite breakpoint formula equals the stated interval integrals -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory Set
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

def countAt {M : ℕ} (s : Fin M → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => u ≤ s i)).card
def rankValue (α : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else α (n - 1)
def rankIntegral {M : ℕ} (α : ℕ → ℝ) (s : Fin M → ℝ) (i : Fin M) : ℝ :=
  ∫ u in (0 : ℝ)..s i, rankValue α (countAt s u)

theorem interval_const {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Ioc a b, f u = C) :
    IntervalIntegrable f volume a b ∧ (∫ u in a..b, f u) = (b - a) * C := by
  have he : EqOn f (fun _ => C) (Set.uIoc a b) := by
    rw [uIoc_of_le hab]
    exact h
  refine ⟨(intervalIntegrable_congr he).mpr intervalIntegrable_const, ?_⟩
  calc
    _ = ∫ _u in a..b, C := intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

theorem count_on_interval {M : ℕ} (t : ℕ → ℝ) (ht : Monotone t) (a : Fin M → ℕ)
    (n : ℕ) {u : ℝ} (hu : u ∈ Ioc (t n) (t (n + 1))) :
    countAt (fun i => t (a i)) u = (Finset.univ.filter (fun i => n < a i)).card := by
  unfold countAt
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_contra hn
    have hh := ht (le_of_not_gt hn)
    linarith [hu.1]
  · intro hi
    exact hu.2.trans (ht (by omega))

theorem rankIntegral_eq_grid {M N : ℕ} (α : ℕ → ℝ) (t : ℕ → ℝ)
    (ht0 : t 0 = 0) (ht : Monotone t) (a : Fin M → ℕ) (ha : ∀ i, a i ≤ N) (i : Fin M) :
    rankIntegral α (fun j => t (a j)) i = gridIntegral (N := N) α t a i := by
  let f : ℝ → ℝ := fun u => rankValue α (countAt (fun j => t (a j)) u)
  let β : ℕ → ℝ := fun n => (t (n + 1) - t n) *
    α ((Finset.univ.filter (fun j => n < a j)).card - 1)
  have hseg (n : ℕ) (hn : n < a i) :
      IntervalIntegrable f volume (t n) (t (n + 1)) ∧
        (∫ u in t n..t (n + 1), f u) = β n := by
    apply interval_const (ht (Nat.le_succ n))
    intro u hu
    unfold f
    rw [count_on_interval t ht a n hu]
    have hne : (Finset.univ.filter (fun j => n < a j)).card ≠ 0 := by
      apply Nat.ne_of_gt
      exact Finset.card_pos.mpr ⟨i, by simp [hn]⟩
    simp [rankValue, hne]
  have hint := intervalIntegral.sum_integral_adjacent_intervals (fun n hn => (hseg n hn).1)
  have hsum : (∑ n ∈ Finset.range (a i), β n) = ∫ u in t 0..t (a i), f u := by
    rw [← hint]
    apply Finset.sum_congr rfl
    intro n hn
    exact (hseg n (Finset.mem_range.mp hn)).2.symm
  unfold rankIntegral
  change (∫ u in 0..t (a i), f u) = _
  rw [← ht0, ← hsum]
  have hfilter : (Finset.range N).filter (fun n => n < a i) = Finset.range (a i) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    have hi := ha i
    omega
  change (∑ n ∈ Finset.range (a i), β n) = ∑ l : Fin N, if l.val < a i then β l.val else 0
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < a i then β n else 0),
    ← Finset.sum_filter, hfilter]

end GeneralizedKServer.UpperBound.IntervalPolynomial

module

public import UpperBound.IntervalEnvelope

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Ordered-distance potentials, with named multiplicities retained -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.OrderedPotential

def sorted {M : ℕ} (u : Fin M → ℝ) : Fin M → ℝ := u ∘ Tuple.sort u
def count {M : ℕ} (u : Fin M → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => u i ≤ t)).card

theorem count_perm {M : ℕ} (u : Fin M → ℝ) (e : Equiv.Perm (Fin M)) (t : ℝ) :
    count (u ∘ e) t = count u t := by
  simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Equiv.sum_comp e (fun i => if u i ≤ t then 1 else 0)

theorem sorted_le_iff {M : ℕ} (u : Fin M → ℝ) (j : Fin M) (t : ℝ) :
    sorted u j ≤ t ↔ j.val < count u t := by
  have h := Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort u) (a := t) (j := j)
  change j.val < count (u ∘ Tuple.sort u) t ↔ sorted u j ≤ t at h
  rw [count_perm] at h
  exact h.symm

theorem sorted_mono {M : ℕ} {u v : Fin M → ℝ} (h : ∀ i, u i ≤ v i) :
    ∀ j, sorted u j ≤ sorted v j := by
  intro j
  apply (sorted_le_iff u j _).mpr
  have hj := (sorted_le_iff v j (sorted v j)).mp le_rfl
  apply lt_of_lt_of_le hj
  apply Finset.card_mono
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (h i).trans hi

theorem sorted_add {M : ℕ} (u : Fin M → ℝ) (c : ℝ) (j : Fin M) :
    sorted (fun i => u i + c) j = sorted u j + c := by
  have h : Monotone ((fun i => u i + c) ∘ Tuple.sort u) :=
    fun i j hij => add_le_add_left (Tuple.monotone_sort u hij) c
  exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) j).symm

def value {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) : ℝ :=
  ∑ j, α j.val * sorted u j

theorem value_nonneg {M : ℕ} (α : ℕ → ℝ) (hα : ∀ j, 0 ≤ α j)
    (u : Fin M → ℝ) (hu : ∀ i, 0 ≤ u i) : 0 ≤ value α u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hα _) (hu _)

theorem value_mono {M : ℕ} (α : ℕ → ℝ) (hα : ∀ j, 0 ≤ α j)
    {u v : Fin M → ℝ} (h : ∀ i, u i ≤ v i) : value α u ≤ value α v :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sorted_mono h j) (hα _)

theorem value_add {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (c : ℝ) :
    value α (fun i => u i + c) = value α u + (∑ j : Fin M, α j.val) * c := by
  simp only [value, sorted_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

theorem value_shift_bound {M : ℕ} (α : ℕ → ℝ) (hα : ∀ j, 0 ≤ α j)
    {u v : Fin M → ℝ} {c : ℝ} (h : ∀ i, u i ≤ v i + c) :
    value α u ≤ value α v + (∑ j : Fin M, α j.val) * c := by
  simpa only [value_add] using! value_mono α hα h

def potential {M : ℕ} {X : Type*} [PseudoMetricSpace X] (A : Fin M → X) (x : X) : ℝ :=
  value TrackerWeights.alpha (fun i => dist x (A i))

theorem potential_nonneg {M : ℕ} {X : Type*} [PseudoMetricSpace X] (A : Fin M → X) (x : X) :
    0 ≤ potential A x := value_nonneg _ (fun j => (TrackerWeights.alpha_pos j).le) _ (fun _ => dist_nonneg)

theorem potential_lipschitz {M : ℕ} {X : Type*} [PseudoMetricSpace X]
    (A : Fin M → X) (x y : X) :
    |potential A x - potential A y| ≤ TrackerWeights.A M * dist x y := by
  have hxy := value_shift_bound TrackerWeights.alpha (fun j => (TrackerWeights.alpha_pos j).le)
    (fun i => show dist x (A i) ≤ dist y (A i) + dist x y by linarith [dist_triangle x y (A i)])
  have hyx := value_shift_bound TrackerWeights.alpha (fun j => (TrackerWeights.alpha_pos j).le)
    (fun i => show dist y (A i) ≤ dist x (A i) + dist x y by
      linarith [dist_triangle y x (A i), dist_comm x y])
  rw [Fin.sum_univ_eq_sum_range] at hxy hyx
  change |value TrackerWeights.alpha (fun i => dist x (A i)) -
    value TrackerWeights.alpha (fun i => dist y (A i))| ≤
    (∑ i ∈ Finset.range M, TrackerWeights.alpha i) * dist x y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem potential_initial {M : ℕ} {X : Type*} [PseudoMetricSpace X] (x : X) :
    potential (fun _ : Fin M => x) x = 0 := by
  simp [potential, value, sorted]

end GeneralizedKServer.UpperBound.OrderedPotential

module

public import UpperBound.PotentialReplacement

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The interval envelope bounds every replacement increment -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory Set
namespace GeneralizedKServer.UpperBound.OrderedPotential

theorem count_positive_parts {M : ℕ} (u : Fin M → ℝ) (v q : ℝ) (hq : 0 < q) :
    IntervalPolynomial.countAt (fun j => max 0 (v - u j)) q = count u (v - q) := by
  unfold IntervalPolynomial.countAt count
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_max_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; right; linarith

theorem value_update_le_rankIntegral {M : ℕ} (α : ℕ → ℝ) (hα : ∀ j, 0 ≤ α j)
    (u : Fin M → ℝ) (hu : ∀ j, 0 ≤ u j) (i : Fin M) (v : ℝ) :
    value α (Function.update u i v) - value α u ≤
      IntervalPolynomial.rankIntegral α (fun j => max 0 (v - u j)) i := by
  by_cases hv : u i ≤ v
  · have hs : max 0 (v - u i) = v - u i := max_eq_right (sub_nonneg.mpr hv)
    have he : IntervalPolynomial.rankIntegral α (fun j => max 0 (v - u j)) i =
        ∫ q in (0 : ℝ)..(v - u i), α (count u (v - q) - 1) := by
      unfold IntervalPolynomial.rankIntegral
      dsimp only
      rw [hs]
      apply integral_congr_Ioo (sub_nonneg.mpr hv)
      intro q hq
      rw [count_positive_parts u v q hq.1]
      have hp : 0 < count u (v - q) := Finset.card_pos.mpr ⟨i, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        linarith [hq.2]⟩
      simp [IntervalPolynomial.rankValue, hp.ne']
    rw [he, intervalIntegral.integral_comp_sub_left (fun t => α (count u t - 1)) v,
      sub_sub_cancel, sub_zero]
    exact (value_update_integral α u i hu v hv).2.le
  · have hsi : max 0 (v - u i) = 0 := max_eq_left (by linarith)
    simp only [IntervalPolynomial.rankIntegral, hsi, intervalIntegral.integral_same]
    apply sub_nonpos.mpr
    apply value_mono α hα
    intro j
    by_cases hj : j = i
    · subst j; simp; linarith
    · simp [Function.update_of_ne hj]

theorem value_insert_zero {M : ℕ} (α : ℕ → ℝ) (hα : Antitone α)
    (u : Fin M → ℝ) (hu : ∀ j, 0 ≤ u j) (hum : Monotone u) (i : Fin M) :
    value α (Function.update u i 0) - value α u ≤ -α i.val * u i := by
  let w := Function.update u i 0
  have hw (j : Fin M) : 0 ≤ w j := by by_cases h : j = i <;> simp_all [w, Function.update_of_ne]
  have hwi : w i = 0 := by simp [w]
  have hback : Function.update w i (u i) = u := by
    ext j
    by_cases h : j = i <;> simp [w, h, Function.update_of_ne]
  have he := value_update_integral α w i hw (u i) (by rw [hwi]; exact hu i)
  rw [hwi, hback] at he
  have hbound : α i.val * u i ≤ ∫ t in (0 : ℝ)..u i, α (count w t - 1) := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo (hu i)
      (show IntervalIntegrable (fun _ : ℝ => α i.val) volume 0 (u i) from intervalIntegrable_const)
      he.1 (fun t ht => show α i.val ≤ α (count w t - 1) from ?_)
    · simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using! hh
    have hc := count_update_between w i (u i) t (by rw [hwi]; exact ht.1.le) ht.2
    rw [hback] at hc
    have hct : count u t ≤ i.val := by
      have hs : sorted u i = u i := by
        simp [sorted, (Tuple.sort_eq_refl_iff_monotone).mpr hum]
      have hh := sorted_le_iff u i t
      rw [hs] at hh
      by_contra hn
      have : u i ≤ t := hh.mpr (by omega)
      linarith [ht.2]
    apply hα
    omega
  linarith [he.2]

theorem value_perm {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (e : Equiv.Perm (Fin M)) :
    value α (u ∘ e) = value α u := by
  unfold value sorted
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]

theorem potential_update {M : ℕ} {X : Type*} [PseudoMetricSpace X]
    (A : Fin M → X) (x r : X) (i : Fin M) :
    potential (Function.update A i r) x =
      value TrackerWeights.alpha (Function.update (fun j => dist x (A j)) i (dist x r)) := by
  unfold potential
  apply congrArg (value TrackerWeights.alpha)
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem potential_perm {M : ℕ} {X : Type*} [PseudoMetricSpace X]
    (A : Fin M → X) (x : X) (e : Equiv.Perm (Fin M)) :
    potential (A ∘ e) x = potential A x :=
  value_perm TrackerWeights.alpha (fun j => dist x (A j)) e

end GeneralizedKServer.UpperBound.OrderedPotential

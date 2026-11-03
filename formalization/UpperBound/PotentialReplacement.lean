module

public import UpperBound.PotentialIntegral

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Exact change under a single named replacement -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory Set
namespace GeneralizedKServer.UpperBound.OrderedPotential

theorem ae_on_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → f t = g t := by
  filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with t ht
  rw [uIoc_of_le hab]
  exact fun hu => h t (ht.mpr hu)

theorem integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_on_interval hab h)

theorem integrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable g volume a b := by
  apply hf.congr_ae
  exact (ae_restrict_iff' measurableSet_uIoc).mpr (ae_on_interval hab h)

theorem value_update_integral {M : ℕ} (α : ℕ → ℝ) (u : Fin M → ℝ) (i : Fin M)
    (hu : ∀ j, 0 ≤ u j) (v : ℝ) (hv : u i ≤ v) :
    IntervalIntegrable (fun t => α (count u t - 1)) volume (u i) v ∧
    value α (Function.update u i v) - value α u = ∫ t in u i..v, α (count u t - 1) := by
  let w := Function.update u i v
  let g : ℝ → ℝ := fun t => tail α w t - tail α u t
  have hw (j : Fin M) : 0 ≤ w j := by
    by_cases h : j = i
    · subst j; simpa [w] using! (hu i).trans hv
    · simpa [w, Function.update_of_ne h] using! hu j
  have hg (a b : ℝ) : IntervalIntegrable g volume a b :=
    (tail_integrable α w a b).sub (tail_integrable α u a b)
  have he (t : ℝ) (ht : t ∈ Ioo (u i) v) : g t = α (count u t - 1) := by
    simpa [g, w, ht.1.le, ht.2] using! tail_update α u i v hv t
  refine ⟨integrable_congr_Ioo hv he (hg _ _), ?_⟩
  let D : ℝ := (∑ j, u j) + v
  have huD (j : Fin M) : u j ≤ D := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin M))) => hu k) (Finset.mem_univ j)
    dsimp [D]; linarith [hu i]
  have hvD : v ≤ D := by dsimp [D]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) => hu j)]
  have hwD (j : Fin M) : w j ≤ D := by
    by_cases h : j = i
    · subst j; simpa [w] using! hvD
    · simpa [w, Function.update_of_ne h] using! huD j
  have hfull : (∫ t in (0 : ℝ)..D, g t) = value α w - value α u := by
    rw [show g = fun t => tail α w t - tail α u t from rfl,
      intervalIntegral.integral_sub (tail_integrable α w 0 D) (tail_integrable α u 0 D),
      tail_integral α w hw hwD, tail_integral α u hu huD]
  have hleft : (∫ t in (0 : ℝ)..u i, g t) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..u i, (0 : ℝ) := integral_congr_Ioo (hu i) (by
        intro t ht
        simpa [g, w, not_le.mpr ht.2] using! tail_update α u i v hv t)
      _ = 0 := by simp
  have hright : (∫ t in v..D, g t) = 0 := by
    calc
      _ = ∫ _t in v..D, (0 : ℝ) := integral_congr_Ioo hvD (by
        intro t ht
        simpa [g, w, not_lt.mpr ht.1.le] using! tail_update α u i v hv t)
      _ = 0 := by simp
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hg 0 (u i)) (hg (u i) v)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hg 0 v) (hg v D)
  rw [hleft, zero_add] at h₁
  rw [hright, add_zero, hfull, ← h₁] at h₂
  exact h₂.symm.trans (integral_congr_Ioo hv he)

end GeneralizedKServer.UpperBound.OrderedPotential

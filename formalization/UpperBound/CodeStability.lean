module

public import UpperBound.NameCode

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Temporal stability of the name-indexed radial code (GI13) -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.NameCode
variable {P : ℕ}

theorem radius_high_eq (u v : NameMetric P) {R : ℝ}
    (h : SingleLinkage.AgreementAbove u v R) (j : Fin (P - 1)) (hj : R < radius u j) :
    radius u j = radius v j := by
  have he (ℓ : Fin P) (hℓ : ℓ < index j) : u (index j) ℓ = v (index j) ℓ := by
    by_contra hn
    have hh := (h (index j) ℓ hn).1
    have hr := radius_le u j ℓ hℓ
    linarith
  apply le_antisymm
  · apply Finset.le_inf' (lower_nonempty j) _
    intro ℓ hℓ
    rw [← he ℓ (Finset.mem_Iio.mp hℓ)]
    exact radius_le u j ℓ (Finset.mem_Iio.mp hℓ)
  · apply Finset.le_inf' (lower_nonempty j) _
    intro ℓ hℓ
    rw [he ℓ (Finset.mem_Iio.mp hℓ)]
    exact radius_le v j ℓ (Finset.mem_Iio.mp hℓ)

theorem coordinate_high_eq (u v : NameMetric P) {R : ℝ}
    (h : SingleLinkage.AgreementAbove u v R) (x : Fin P) (j : Fin (P - 1))
    (hj : R < radius u j) : code u x j = code v x j := by
  have hr := radius_high_eq u v h j hj
  have hm := SingleLinkage.cuts_of_agreement h hj (index j) x
  have he : active u x j ↔ active v x j := by unfold active; rw [← hr]; exact and_congr_right (fun _ => hm)
  have hs : symbol u j = symbol v j := Radial.ext (NNReal.eq hr)
  simp only [code, he, hs]

theorem cost_le_radius (u : NameMetric P) (x : Fin P) (j : Fin (P - 1)) :
    ((code u x j).cost : ℝ) ≤ radius u j := by
  unfold code
  split
  · exact le_rfl
  · exact radius_nonneg u j

theorem stability (u v : NameMetric P) {R : ℝ} (hR : 0 ≤ R)
    (h : SingleLinkage.AgreementAbove u v R) (x : Fin P) : dist (code u x) (code v x) ≤ R := by
  apply (dist_pi_le_iff hR).mpr
  intro j
  by_cases hu : R < radius u j
  · rw [coordinate_high_eq u v h x j hu, dist_self]
    exact hR
  · by_cases hv : R < radius v j
    · have hsym : SingleLinkage.AgreementAbove v u R := fun a b hn => (h a b (Ne.symm hn)).symm
      rw [coordinate_high_eq v u hsym x j hv, dist_self]
      exact hR
    · exact (Radial.dist_le_cost _ _).trans
        (max_le ((cost_le_radius u x j).trans (le_of_not_gt hu))
          ((cost_le_radius v x j).trans (le_of_not_gt hv)))

end GeneralizedKServer.UpperBound.NameCode

module

public import UpperBound.CanonicalOffline

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite positive movement gaps and first-miss budgets -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

theorem algCost_snoc {s : Config X} (A : OnlineAlg s D) (h : List (Request X D)) (r : Request X D) :
    algCost A (h ++ [r]) = algCost A h + d1 (A.pos h) (A.pos (h ++ [r])) := historyCost_snoc _ _ _

@[simp] theorem algCost_singleton {s : Config X} (A : OnlineAlg s D) (r : Request X D) :
    algCost A [r] = d1 s (A.pos [r]) := by
  have h := algCost_snoc A [] r
  simpa only [List.nil_append, algCost, historyCost_nil, A.initial, zero_add] using! h

theorem algCost_endpoint {s : Config X} (A : OnlineAlg s D) (hist : List (Request X D)) :
    d1 s (A.pos hist) ≤ algCost A hist := by
  have h := endpoint_cost_le (A.pos []) (historyPositions A.pos hist)
  rw [historyPositions_end, historyPositions_cost, A.initial] at h
  exact h

namespace BudgetRemoval
variable [∀ i, Fintype (X i)]

/-- Includes singleton configuration spaces: then any positive gap works. -/
theorem exists_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Config X, x ≠ y → δ ≤ d1 x y := by
  let S := (Finset.univ : Finset (Config X × Config X)).filter (fun p => p.1 ≠ p.2)
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => d1 p.1 p.2) hs
    refine ⟨d1 p.1 p.2, lt_of_le_of_ne (d1_nonneg _ _) ?_, fun x y hxy => ?_⟩
    · exact Ne.symm (fun hz => (Finset.mem_filter.mp hp).2 ((d1_eq_zero_iff _ _).mp hz))
    · exact hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  · refine ⟨1, by norm_num, fun x y hxy => ?_⟩
    exact False.elim (hs ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩)

theorem first_miss_opt_pos (s : Config X) (r : Request X D) (hmiss : ¬ Serves s r.options) :
    0 < optCost s [r] := by
  obtain ⟨tr, he⟩ := optCost_attained s [r]
  rw [he, tr.cost_eq_sum s]
  simp only [List.length_singleton, Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Trace.vertices_zero]
  have hs := tr.vertices_legal s (0 : Fin 1)
  have hn : s ≠ tr.vertices s 1 := by
    intro h
    apply hmiss
    change Serves (tr.vertices s 1) r.options at hs
    rwa [← h] at hs
  exact lt_of_le_of_ne (d1_nonneg _ _) (Ne.symm (fun hz => hn ((d1_eq_zero_iff _ _).mp hz)))

def horizon (C δ budget : ℝ) : ℕ := ⌊C * budget / δ⌋₊ + 1

theorem horizon_pos (C δ budget : ℝ) : 0 < horizon C δ budget := Nat.succ_pos _

theorem horizon_gap (C δ budget : ℝ) (hδ : 0 < δ) : C * budget < (horizon C δ budget : ℝ) * δ := by
  have h := Nat.lt_floor_add_one (C * budget / δ)
  rw [div_lt_iff₀ hδ] at h
  simpa only [horizon, Nat.cast_add, Nat.cast_one] using! h

theorem length_lt_horizon (C δ budget cost : ℝ) (hδ : 0 < δ) (n : ℕ)
    (hsteps : (n : ℝ) * δ ≤ cost) (hcap : cost ≤ C * budget) : n < horizon C δ budget := by
  have h := (hsteps.trans hcap).trans_lt (horizon_gap C δ budget hδ)
  exact_mod_cast (mul_lt_mul_iff_left₀ hδ).mp h

end BudgetRemoval
end GeneralizedKServer.UpperBound

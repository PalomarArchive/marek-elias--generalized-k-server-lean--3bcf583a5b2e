module

public import TowerLowerBound.MicroTracking

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! The four accounting terms for every finite micro-prefix: outer movement,
within-block tracking, block entries, and the number of completed blocks. -/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

/-- Append one pending serving point uniformly. At an exact boundary or an empty
history the extra point is unused by the actual lifted trace. -/
theorem outer_comparison_extension_bound {d h g m} (G : SetChasingRule g m) (size : m = N d)
    (certificate : RuleCertificate G (Fin h)) (es : List (Fin (d + 1))) :
    ∃ P : Fin h → SetTrace g.Y 0 (extendedRequests G size (microInitial d G) es),
      (∑ i, (P i).cost) ≤ G.cost G.initial (outerReplies G size (microInitial d G) es) + g.B + h * g.D := by
  let replies := outerReplies G size (microInitial d G) es
  have valid : G.Valid G.initial replies := outerReplies_valid G size (microInitial d G) es
  obtain ⟨P, hP⟩ := certificate replies valid
  let final := G.run G.initial replies
  obtain ⟨q, hq⟩ := G.ask_nonempty final
  have hy := G.ask_mem final hq
  have heq : G.requests G.initial replies ++ [G.ask final] =
      extendedRequests G size (microInitial d G) es := (extendedRequests_eq G size (microInitial d G) es).symm
  let T : Fin h → SetTrace g.Y 0 (extendedRequests G size (microInitial d G) es) :=
    fun i => ((P i).snoc (G.ask final) q hq hy).castRequests heq
  refine ⟨T, ?_⟩
  have each : ∀ i, (T i).cost ≤ (P i).cost + g.D := by
    intro i
    dsimp only [T]
    rw [SetTrace.castRequests_cost, SetTrace.snoc_cost]
    have hd := outer_distance_le g (lineEnd_mem g.Y g.zero_mem (P i).supported) hy
    omega
  calc
    (∑ i, (T i).cost) ≤ ∑ i, ((P i).cost + g.D) := Finset.sum_le_sum (fun i _ => each i)
    _ = (∑ i, (P i).cost) + h * g.D := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      change (∑ i, (P i).cost) + h * g.D ≤ G.cost G.initial replies + g.B + h * g.D
      omega

theorem completed_blocks_le_outer_cost {d g m} (G : SetChasingRule g m) (size : m = N d)
    (es : List (Fin (d + 1))) :
    ((outerReplies G size (microInitial d G) es).length : ℝ) ≤
      (G.cost G.initial (outerReplies G size (microInitial d G) es) : ℝ) := by
  exact_mod_cast G.length_le_cost G.initial _ (outerReplies_valid G size (microInitial d G) es)

theorem block_entry_budget {d h η} (S : Scales d h η) (J : ℝ) :
    (h : ℝ) * (helperSpan S * (J + 1)) = η * (J + 1) := by
  rw [← mul_assoc, helperSpan_total]

/-- Simultaneous tracking with the outer schedules still visible in the bound.
The final two terms are exactly `η Aaux` and `η (J+1)`. -/
theorem blockwise_tracking_bound {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (es : List (Fin (d + 1)))
    (P : Fin h → SetTrace g.Y 0 (extendedRequests G size (microInitial d G) es)) :
    ∃ T : Fin h → Trace (microRequests S G size (microInitial d G) es),
      (∀ i, FeasibleIn (microSupport S g) _ (T i)) ∧
      (∑ i, (T i).cost) ≤ (∑ i, ((P i).cost : ℝ)) +
        η * microAuxCost S G size (microInitial d G) es +
        η * ((outerReplies G size (microInitial d G) es).length + 1) := by
  classical
  have per := fun i => lift_one_schedule S hh hη G size es (P i)
  choose T feasible bound using per
  refine ⟨T, feasible, ?_⟩
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have rate : (h : ℝ) * (η / (h : ℝ)) = η := by field_simp
  calc
    (∑ i, (T i).cost) ≤ ∑ i, (((P i).cost : ℝ) +
        η / (h : ℝ) * microAuxCost S G size (microInitial d G) es +
        helperSpan S * ((outerReplies G size (microInitial d G) es).length + 1)) :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ = (∑ i, ((P i).cost : ℝ)) +
        ((h : ℝ) * (η / (h : ℝ))) * microAuxCost S G size (microInitial d G) es +
        (h : ℝ) * (helperSpan S * ((outerReplies G size (microInitial d G) es).length + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by rw [rate, block_entry_budget]

/-- Equation (P), for every finite event prefix, without a block-termination
assumption. All support and feasibility obligations refer to the actual requests. -/
theorem lifted_prefix_bound {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (certificate : RuleCertificate G (Fin h))
    (es : List (Fin (d + 1))) :
    ∃ T : Fin h → Trace (microRequests S G size (microInitial d G) es),
      (∀ i, FeasibleIn (microSupport S g) _ (T i)) ∧
      (∑ i, (T i).cost) ≤ (1 + η) * microCost S G size (microInitial d G) es +
        ((g.B : ℝ) + (h : ℝ) * (g.D : ℝ) + η) := by
  obtain ⟨P, outerBound⟩ := outer_comparison_extension_bound G size certificate es
  obtain ⟨T, feasible, tracking⟩ := blockwise_tracking_bound S hh hη G size es P
  refine ⟨T, feasible, ?_⟩
  have outR : (∑ i, ((P i).cost : ℝ)) ≤
      (G.cost G.initial (outerReplies G size (microInitial d G) es) : ℝ) +
        (g.B : ℝ) + (h : ℝ) * (g.D : ℝ) := by exact_mod_cast outerBound
  have blocks := completed_blocks_le_outer_cost G size es
  have scaled := mul_le_mul_of_nonneg_left blocks hη.le
  have split := microCost_split S G size (microInitial d G) es
  have auxNonneg := microAux_nonneg S G size (microInitial d G) es
  change microCost S G size (microInitial d G) es = microAuxCost S G size (microInitial d G) es +
    (G.cost G.initial (outerReplies G size (microInitial d G) es) : ℝ) at split
  nlinarith

end GeneralizedKServer.TowerLowerBound

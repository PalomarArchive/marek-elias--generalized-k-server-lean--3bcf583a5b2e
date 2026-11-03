module

public import UpperBound.StandardRelationWitness
public import UpperBound.Finiteness

/-! # Refined ultrametric selection finiteness (Corollary 3.2)

Requests may be empty or pins, but contain at most one literal per coordinate.
Labels and locations are separate: zero distances and repeated locations are
allowed. Feasibility always means a selection on the entire source.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.RefinedFiniteness
universe u v w
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T] [IsUltrametricDist T]

/-- Finiteness on the finite labelled pseudoultrametric itself. All its source
points are retained when a subfamily of requests is selected. -/
theorem finite_source_infeasible_witness [Fintype T] (base : Config X) (req : T → Cross X)
    (hstandard : ∀ a, PartialStandard (req a)) (hinfeas : ¬ SelectionFeasible id req Finset.univ) :
    ∃ J : Finset T, J.card ≤ SupportRecurrence.F k ∧ ¬ SelectionFeasible id req J := by
  have hS : (Finset.univ : Finset T).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hinfeas (he ▸ SelectionFeasible.empty base id req)
  obtain ⟨V, hV, eV, J, hJ, hcJ, eJ⟩ := exists_standard_relation_witness req hstandard Finset.univ hS
  refine ⟨J, hcJ.trans (SupportRecurrence.witnessBudget_le k _), ?_⟩
  intro hj
  obtain ⟨z, hz⟩ := (SelectionFeasible.realizes_iff base req J hS).mp hj
  apply hinfeas
  apply (SelectionFeasible.realizes_iff base req Finset.univ hS).mpr
  exact ⟨z, (eV z).mp ((eJ z).mpr hz)⟩

/-- **Corollary 3.2.** An infeasible family has an infeasible subfamily of at most
`F_k = H_k ^ H_k` original labels. Targets have no rank/cardinality/diameter assumption.
Taking finite targets and a finite source gives the manuscript's statement. -/
theorem ultrametric_selection_finiteness {Λ : Type w} [Fintype Λ] (base : Config X)
    (loc : Λ → T) (req : Λ → Cross X) (hstandard : ∀ a, PartialStandard (req a))
    (hinfeas : ¬ SelectionFeasible loc req Finset.univ) :
    ∃ J : Finset Λ, J.card ≤ SupportRecurrence.F k ∧ ¬ SelectionFeasible loc req J := by
  let : PseudoMetricSpace Λ := PseudoMetricSpace.induced loc inferInstance
  let : IsUltrametricDist Λ := ⟨fun a b c => dist_triangle_max (loc a) (loc b) (loc c)⟩
  have equiv (J : Finset Λ) : SelectionFeasible loc req J ↔ SelectionFeasible id req J := by
    constructor
    · rintro ⟨f, hf, hs⟩
      exact ⟨fun a => f (loc a), fun a b i => hf (loc a) (loc b) i, hs⟩
    · rintro ⟨f, hf, hs⟩
      obtain ⟨g, hg, he⟩ := extend_label_values base loc f hf
      exact ⟨g, hg, fun a ha => he a ▸ hs a ha⟩
  obtain ⟨J, hc, hj⟩ := finite_source_infeasible_witness base req hstandard
    (fun h => hinfeas ((equiv Finset.univ).mpr h))
  exact ⟨J, hc, fun h => hj ((equiv J).mp h)⟩

/-- Equivalent local-to-global form used by the moment selector. -/
theorem ultrametric_selection_of_small_subfamilies {Λ : Type w} [Fintype Λ] (base : Config X)
    (loc : Λ → T) (req : Λ → Cross X) (hstandard : ∀ a, PartialStandard (req a))
    (hlocal : ∀ J : Finset Λ, J.card ≤ SupportRecurrence.F k → SelectionFeasible loc req J) :
    SelectionFeasible loc req Finset.univ := by
  by_contra hn
  obtain ⟨J, hc, hj⟩ := ultrametric_selection_finiteness base loc req hstandard hn
  exact hj (hlocal J hc)

end GeneralizedKServer.UpperBound.RefinedFiniteness

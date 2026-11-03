module

public import UpperBound.RefinedFiniteness
import all AuditSupport

/-! # Deterministic refinement checkpoint 3: statements and proof dependencies -/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.RefinedFinitenessAudit
universe u v w
variable {k : ℕ} {X : Fin k → Type u}
  [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T] [IsUltrametricDist T]

example : SupportRecurrence.H k =
    ∏ s ∈ Finset.Ico 1 (k + 1), (k.choose s * SupportRecurrence.b s + 1) :=
  SupportRecurrence.H_eq_prod k

-- Expand both the witness constant and the meaning of selection feasibility.
example {Λ : Type w} [Fintype Λ] (base : Config X) (loc : Λ → T)
    (req : Λ → Cross X)
    (hstandard : ∀ a, Set.InjOn Sigma.fst (↑(req a) : Set (Sigma X)))
    (hinfeas : ¬ ∃ f : T → Config X,
      (∀ a b i, dist (f a i) (f b i) ≤ dist a b) ∧
      ∀ a ∈ (Finset.univ : Finset Λ), ∃ p ∈ req a, f (loc a) p.1 = p.2) :
    ∃ J : Finset Λ,
      J.card ≤ (∏ s ∈ Finset.Ico 1 (k + 1), (k.choose s * SupportRecurrence.b s + 1)) ^
        (∏ s ∈ Finset.Ico 1 (k + 1), (k.choose s * SupportRecurrence.b s + 1)) ∧
      ¬ ∃ f : T → Config X,
        (∀ a b i, dist (f a i) (f b i) ≤ dist a b) ∧
        ∀ a ∈ J, ∃ p ∈ req a, f (loc a) p.1 = p.2 := by
  simpa only [SupportRecurrence.F, SupportRecurrence.H_eq_prod,
    SelectionFeasible, CoordinateNonexpansive, Serves] using
    RefinedFiniteness.ultrametric_selection_finiteness base loc req hstandard hinfeas

example {Λ : Type w} [Fintype Λ] (base : Config X) (loc : Λ → T)
    (req : Λ → Cross X) (hstandard : ∀ a, PartialStandard (req a))
    (hlocal : ∀ J : Finset Λ, J.card ≤ SupportRecurrence.F k → SelectionFeasible loc req J) :
    SelectionFeasible loc req Finset.univ :=
  RefinedFiniteness.ultrametric_selection_of_small_subfamilies base loc req hstandard hlocal

example (p : Sigma X) : PartialStandard ({p} : Cross X) := PartialStandard.singleton p
example : PartialStandard (∅ : Cross X) := PartialStandard.empty
example (r : Config X) : PartialStandard (tupleCross r) := PartialStandard.tuple r
example : SupportRecurrence.H 0 = 1 := SupportRecurrence.H_zero
example : SupportRecurrence.F 0 = 1 := SupportRecurrence.F_zero
example : SupportRecurrence.H 2 = 63 := SupportRecurrence.H_two

end GeneralizedKServer.UpperBound.RefinedFinitenessAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.RefinedFiniteness.ultrametric_selection_finiteness,
    ``GeneralizedKServer.UpperBound.RefinedFiniteness.ultrametric_selection_of_small_subfamilies,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.H_eq_prod]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.StandardGenerated.support_bound,
    ``GeneralizedKServer.UpperBound.StandardGenerated.dimension_count_le,
    ``GeneralizedKServer.UpperBound.Flat.core_inter,
    ``GeneralizedKServer.UpperBound.Flat.core_image,
    ``GeneralizedKServer.UpperBound.StandardGenerated.supportRank_strict,
    ``GeneralizedKServer.UpperBound.StandardGenerated.supportRank_image_le,
    ``GeneralizedKServer.UpperBound.exists_ranked_relation_witness,
    ``GeneralizedKServer.UpperBound.exists_standard_relation_witness,
    ``GeneralizedKServer.UpperBound.Hierarchy.exists_split,
    ``GeneralizedKServer.UpperBound.Realizes.project_exact,
    ``GeneralizedKServer.UpperBound.Realizes.split_iff,
    ``GeneralizedKServer.UpperBound.SelectionFeasible.realizes_iff,
    ``GeneralizedKServer.UpperBound.extend_label_values,
    ``GeneralizedKServer.UpperBound.NearestAnchor.exists_extension,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.witnessBudget_le]
  for name in required do
    unless state.visited.contains name do
      throwError "Refined finiteness dependency missing: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Refined finiteness axiom audit failed: {forbidden}"
  logInfo m!"Refined finiteness checkpoint 3 audit passed: {required.size} required ingredients; axioms {state.axioms}."

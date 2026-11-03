module

public import UpperBound.RelationWitness
public import UpperBound.NearestAnchor

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Rank-independent ultrametric selection finiteness (Theorem 3.1)

The exported theorem has a separate finite label type and location map, permits
empty crosses and repeated/zero-distance locations, and bounds a witness by the
explicit `Constants.F k D`. No geometric contract is an input.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T] [IsUltrametricDist T]

/-- Coordinatewise nonexpansiveness; this is deliberately not the sum metric. -/
def CoordinateNonexpansive (f : T → Config X) : Prop :=
  ∀ a b i, dist (f a i) (f b i) ≤ dist a b

def SelectionFeasible {Λ : Type w} (loc : Λ → T) (req : Λ → Cross X) (J : Finset Λ) : Prop :=
  ∃ f : T → Config X, CoordinateNonexpansive f ∧ ∀ a ∈ J, Serves (f (loc a)) (req a)

namespace SelectionFeasible

omit [∀ i, IsUltrametricDist (X i)] [IsUltrametricDist T] in
theorem empty (base : Config X) {Λ : Type w} (loc : Λ → T) (req : Λ → Cross X) :
    SelectionFeasible loc req ∅ := by
  exact ⟨fun _ => base, fun _ _ _ => by simp, by simp⟩

omit [IsUltrametricDist T] in
theorem realizes_iff [Fintype T] (base : Config X) (req : T → Cross X) (J : Finset T)
    (hS : (Finset.univ : Finset T).Nonempty) :
    SelectionFeasible id req J ↔ ∃ z, Realizes req Finset.univ J
      (Hierarchy.radius Finset.univ hS) (Hierarchy.radius_nonneg hS) z := by
  constructor
  · rintro ⟨f, hl, hs⟩
    have hS' := hS
    obtain ⟨a, ha⟩ := hS'
    refine ⟨fun i => Balls.mk _ _ (Sum.inl (f a i)), fun b i => Sum.inl (f b i), ?_, ?_, ?_⟩
    · intro b hb i
      exact Balls.mk_eq.mpr ((hl b a i).trans (Hierarchy.dist_le_radius hS hb ha))
    · intro b hb c hc i
      exact hl b c i
    · intro b hb
      obtain ⟨p, hp, he⟩ := hs b hb
      exact ⟨p, hp, congrArg Sum.inl he⟩
  · rintro ⟨z, f, hf, hl, hs⟩
    refine ⟨fun a i => Balls.retract (base i) (f a i), ?_, ?_⟩
    · intro a b i
      exact Balls.retract_dist_le (base i) dist_nonneg (hl a (Finset.mem_univ a) b (Finset.mem_univ b) i)
    · intro a ha
      obtain ⟨p, hp, he⟩ := hs a ha
      exact ⟨p, hp, by change Balls.retract (base p.1) (f a p.1) = p.2; rw [he]; rfl⟩

end SelectionFeasible

/-- Finiteness on the finite labelled pseudoultrametric itself. All its source
points are retained when a subfamily of requests is selected. -/
theorem finite_source_infeasible_witness [Fintype T] (base : Config X) (req : T → Cross X)
    (hwidth : ∀ a, (req a).card ≤ D) (hinfeas : ¬ SelectionFeasible id req Finset.univ) :
    ∃ J : Finset T, J.card ≤ Constants.F k D ∧ ¬ SelectionFeasible id req J := by
  have hS : (Finset.univ : Finset T).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hinfeas (he ▸ SelectionFeasible.empty base id req)
  obtain ⟨V, hV, eV, J, hJ, hcJ, eJ⟩ := exists_relation_witness req hwidth Finset.univ hS
  refine ⟨J, hcJ.trans (witnessBudget_le_F k D _), ?_⟩
  intro hj
  obtain ⟨z, hz⟩ := (SelectionFeasible.realizes_iff base req J hS).mp hj
  apply hinfeas
  apply (SelectionFeasible.realizes_iff base req Finset.univ hS).mpr
  exact ⟨z, (eV z).mp ((eJ z).mpr hz)⟩

omit [∀ i, IsUltrametricDist (X i)] in
/-- A finite family of values on possibly repeated locations extends to the
whole source. The extension stays within each coordinate's assigned values. -/
theorem extend_label_values {Λ : Type w} [Fintype Λ] (base : Config X) (loc : Λ → T)
    (f : Λ → Config X) (hl : ∀ a b i, dist (f a i) (f b i) ≤ dist (loc a) (loc b)) :
    ∃ g : T → Config X, CoordinateNonexpansive g ∧ ∀ a, g (loc a) = f a := by
  let S : Finset T := Finset.univ.image loc
  by_cases hS : S.Nonempty
  · have preimage (a : S) : ∃ b : Λ, loc b = a := by
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp a.property
      exact ⟨b, he⟩
    let pick : S → Λ := fun a => (preimage a).choose
    have hp (a : S) : loc (pick a) = a := (preimage a).choose_spec
    have extensions (i : Fin k) : ∃ g : T → X i,
        (∀ a : S, g a = f (pick a) i) ∧
        (∀ x y, dist (g x) (g y) ≤ dist x y) := by
      obtain ⟨g, hg, hgl, hgr⟩ := NearestAnchor.exists_extension S hS (fun a => f (pick a) i)
        (L := 1) (by norm_num) (fun a b => by simpa only [hp, one_mul] using! hl (pick a) (pick b) i)
      exact ⟨g, hg, by simpa only [one_mul] using! hgl⟩
    choose g hg hgl using extensions
    refine ⟨fun t i => g i t, fun a b i => hgl i a b, ?_⟩
    intro a
    let anchor : S := ⟨loc a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    funext i
    have he : f (pick anchor) i = f a i := dist_le_zero.mp (by simpa only [hp, anchor, dist_self] using! hl (pick anchor) a i)
    exact (hg i anchor).trans he
  · have hnone (a : Λ) : False := hS ⟨loc a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    exact ⟨fun _ => base, fun _ _ _ => by simp, fun a => (hnone a).elim⟩

/-- **Theorem 3.1.** An infeasible family has an infeasible subfamily of at most
`F(k,D)` original labels. Targets have no rank/cardinality/diameter assumption.
Taking finite targets and a finite source gives the manuscript's statement. -/
theorem ultrametric_selection_finiteness {Λ : Type w} [Fintype Λ] (base : Config X)
    (loc : Λ → T) (req : Λ → Cross X) (hwidth : ∀ a, (req a).card ≤ D)
    (hinfeas : ¬ SelectionFeasible loc req Finset.univ) :
    ∃ J : Finset Λ, J.card ≤ Constants.F k D ∧ ¬ SelectionFeasible loc req J := by
  letI : PseudoMetricSpace Λ := PseudoMetricSpace.induced loc inferInstance
  letI : IsUltrametricDist Λ := ⟨fun a b c => dist_triangle_max (loc a) (loc b) (loc c)⟩
  have equiv (J : Finset Λ) : SelectionFeasible loc req J ↔ SelectionFeasible id req J := by
    constructor
    · rintro ⟨f, hf, hs⟩
      exact ⟨fun a => f (loc a), fun a b i => hf (loc a) (loc b) i, hs⟩
    · rintro ⟨f, hf, hs⟩
      obtain ⟨g, hg, he⟩ := extend_label_values base loc f hf
      exact ⟨g, hg, fun a ha => he a ▸ hs a ha⟩
  obtain ⟨J, hc, hj⟩ := finite_source_infeasible_witness base req hwidth
    (fun h => hinfeas ((equiv Finset.univ).mpr h))
  exact ⟨J, hc, fun h => hj ((equiv J).mp h)⟩

/-- Equivalent local-to-global form used by the moment selector. -/
theorem ultrametric_selection_of_small_subfamilies {Λ : Type w} [Fintype Λ] (base : Config X)
    (loc : Λ → T) (req : Λ → Cross X) (hwidth : ∀ a, (req a).card ≤ D)
    (hlocal : ∀ J : Finset Λ, J.card ≤ Constants.F k D → SelectionFeasible loc req J) :
    SelectionFeasible loc req Finset.univ := by
  by_contra hn
  obtain ⟨J, hc, hj⟩ := ultrametric_selection_finiteness base loc req hwidth hn
  exact hj (hlocal J hc)

end GeneralizedKServer.UpperBound

module

public import UpperBound.SupportProfiles
public import UpperBound.RelationWitness

/-! # Hierarchy witnesses with the support-wise profile

The geometric hierarchy and its exact semantics are shared with the original
finiteness proof. Only the invariant and its finite rank change.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace GeneralizedKServer.UpperBound
universe u v

/-- The sharper profile is a concrete instance, with all rank laws proved. -/
def standardRelationRank (k : ℕ) : RelationRank.{u} k where
  size := SupportRecurrence.H k
  Valid := StandardGenerated k
  rank := StandardGenerated.supportRank
  inter_valid := StandardGenerated.inter
  image_valid := by
    intro A B q S hq h
    exact .image q hq h
  rank_lt := StandardGenerated.supportRank_lt
  rank_image_le := StandardGenerated.supportRank_image_le
  rank_strict := StandardGenerated.supportRank_strict

variable {k : ℕ} {X : Fin k → Type u}
  [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T] [IsUltrametricDist T]

theorem exists_standard_relation_witness (req : T → Cross X)
    (hstandard : ∀ a, PartialStandard (req a)) (S : Finset T) (hS : S.Nonempty) :
    ∃ V : Finset (Flat (BallAlphabet X (Hierarchy.radius S hS) (Hierarchy.radius_nonneg hS))),
      StandardGenerated k V ∧
      (∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S S _ _ z) ∧
      ∃ J ⊆ S, J.card ≤ witnessBudget (SupportRecurrence.H k) (StandardGenerated.supportRank V) ∧
        ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S J _ _ z := by
  classical
  apply exists_ranked_relation_witness (standardRelationRank k) req _ S hS
  intro a
  apply StandardGenerated.leaf
  intro p hp q hq he
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
  have hpq := hstandard a hp₀ hq₀ he
  cases hpq
  rfl


end GeneralizedKServer.UpperBound

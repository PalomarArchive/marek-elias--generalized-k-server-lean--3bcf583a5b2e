module

public import UpperBound.StandardRelations
public import UpperBound.CodedPools

/-! # The request invariant through prefixes, retention and coordinate coding -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace GeneralizedKServer.UpperBound
universe u v
variable {k D P : ℕ} {X : Fin k → Type u}

def StandardHistory (hist : List (Request X D)) : Prop :=
  ∀ r ∈ hist, PartialStandard r.options

@[simp] theorem StandardHistory.nil : StandardHistory ([] : List (Request X D)) := by
  intro r hr; simp at hr

theorem StandardHistory.of_subset {hist tail : List (Request X D)}
    (h : StandardHistory hist) (ht : tail ⊆ hist) : StandardHistory tail :=
  fun r hr => h r (ht hr)

theorem StandardHistory.take {hist : List (Request X D)} (h : StandardHistory hist) (n : ℕ) :
    StandardHistory (hist.take n) := h.of_subset (List.take_subset _ _)

theorem StandardHistory.append {a b : List (Request X D)} (ha : StandardHistory a) (hb : StandardHistory b) :
    StandardHistory (a ++ b) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem StandardHistory.replicate {r : Request X D} (h : PartialStandard r.options) (n : ℕ) :
    StandardHistory (List.replicate n r) := by
  intro s hs
  have he : s = r := (List.mem_replicate.mp hs).2
  exact he ▸ h

namespace MovingPools
variable [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

omit [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] in
theorem retained_standard (A : Pool X P) {R : Cross X} (h : PartialStandard R) :
    PartialStandard (retained A R) := h.subset (Finset.filter_subset _ _)

variable {Y : Fin k → Type v}

omit [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] in
theorem codedCross_standard (A : Pool X P) (E : ∀ i, X i → Y i)
    {R : Cross X} (h : PartialStandard R) : PartialStandard (codedCross A E R) := by
  classical
  exact (retained_standard A h).image E

end MovingPools
end GeneralizedKServer.UpperBound

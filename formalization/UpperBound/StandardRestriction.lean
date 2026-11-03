module

public import UpperBound.StandardHistory
public import UpperBound.FiniteRestriction

/-! # Finite restrictions preserve the partial-standard request class exactly -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace GeneralizedKServer.UpperBound.Restricted
universe u
variable {k D : ℕ} {X : Fin k → Type u}

theorem liftRequest_standard_iff (S : ∀ i, Set (X i)) (r : Request (Space S) D) :
    PartialStandard (liftRequest S r).options ↔ PartialStandard r.options := by
  constructor
  · intro h p hp q hq he
    apply (pointEmbedding S).injective
    exact h (Finset.mem_map.mpr ⟨p, hp, rfl⟩) (Finset.mem_map.mpr ⟨q, hq, rfl⟩) he
  · intro h p hp q hq he
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    exact congrArg (pointEmbedding S) (h hp' hq' he)

theorem liftWord_standard_iff (S : ∀ i, Set (X i)) (σ : List (Request (Space S) D)) :
    StandardHistory (liftWord S σ) ↔ StandardHistory σ := by
  constructor
  · intro h r hr
    exact (liftRequest_standard_iff S r).mp (h (liftRequest S r) (List.mem_map.mpr ⟨r, hr, rfl⟩))
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact (liftRequest_standard_iff S q).mpr (h q hq)

end GeneralizedKServer.UpperBound.Restricted

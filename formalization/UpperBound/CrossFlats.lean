module

public import UpperBound.Profiles

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Flat
universe u
variable {k D : ℕ} {A : Fin k → Type u}

def hyperplane (p : Sigma A) : Flat A := ⟨Function.update (fun _ => none) p.1 (some p.2)⟩

theorem hyperplane_carrier (p : Sigma A) (x : Config A) : x ∈ (hyperplane p).carrier ↔ x p.1 = p.2 := by
  constructor
  · intro h; exact h p.1 p.2 (by simp [hyperplane])
  · intro h i a ha
    by_cases hi : i = p.1
    · subst i
      have : p.2 = a := by simpa [hyperplane] using! ha
      exact h.trans this
    · simp [hyperplane, Function.update_of_ne hi] at ha

theorem hyperplane_proper (p : Sigma A) : (hyperplane p).dim < k := by
  have hs : (hyperplane p).free ⊂ (Finset.univ : Finset (Fin k)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro he
    have hmem : p.1 ∈ (hyperplane p).free := he ▸ Finset.mem_univ p.1
    simp [free, hyperplane] at hmem
  simpa [dim] using! Finset.card_lt_card hs

def cross (R : Cross A) : Finset (Flat A) := Components.canonical (R.image hyperplane)

theorem cross_carrier (R : Cross A) (x : Config A) : x ∈ unionCarrier (cross R) ↔ Serves x R := by
  rw [cross, canonical_carrier]
  simp only [unionCarrier, Set.mem_setOf_eq, Finset.mem_image, Serves]
  constructor
  · rintro ⟨f, ⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, hp, (hyperplane_carrier p x).mp hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨hyperplane p, ⟨p, hp, rfl⟩, (hyperplane_carrier p x).mpr hx⟩

theorem cross_generated (R : Cross A) (hc : R.card ≤ D) : Generated k D (cross R) := by
  apply Generated.leaf _ (Components.canonical_antichain _)
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Components.canonical_subset _ hf)
    exact hyperplane_proper p
  · exact (Finset.card_le_card (Components.canonical_subset _)).trans (Finset.card_image_le.trans hc)

end GeneralizedKServer.UpperBound.Flat

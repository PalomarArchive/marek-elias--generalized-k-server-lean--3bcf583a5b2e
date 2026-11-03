module

public import UpperBound.CoordinateCore

/-! # Restricting a coordinate core to its actual coordinate product

The explicit enumeration of `I` is only bookkeeping. Restriction reflects the
flat order on supported cylinders, preserves canonical components, and identifies
exact-support components with zero-dimensional components in `|I|` coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable

namespace GeneralizedKServer.UpperBound.Flat
universe u
variable {k : ℕ} {A : Fin k → Type u}

def coreIndex (I : Finset (Fin k)) (j : Fin I.card) : Fin k := (I.equivFin.symm j).val

theorem coreIndex_mem (I : Finset (Fin k)) (j : Fin I.card) : coreIndex I j ∈ I :=
  (I.equivFin.symm j).property

theorem coreIndex_surjective (I : Finset (Fin k)) (i : Fin k) (hi : i ∈ I) :
    ∃ j, coreIndex I j = i := by
  exact ⟨I.equivFin ⟨i, hi⟩, by simp [coreIndex]⟩

abbrev CoreAlphabet (I : Finset (Fin k)) (A : Fin k → Type u) := fun j : Fin I.card => A (coreIndex I j)

def restrictCoreFlat (I : Finset (Fin k)) (f : Flat A) : Flat (CoreAlphabet I A) :=
  ⟨fun j => f.pin (coreIndex I j)⟩

theorem restrictCoreFlat_le_iff (I : Finset (Fin k)) {f g : Flat A} (hg : Supported I g) :
    restrictCoreFlat I f ≤ restrictCoreFlat I g ↔ f ≤ g := by
  constructor
  · intro h i a ha
    have hi : i ∈ I := hg (by simp [ha])
    obtain ⟨j, rfl⟩ := coreIndex_surjective I i hi
    exact h j a ha
  · intro h j a ha; exact h (coreIndex I j) a ha

theorem restrictCoreFlat_injective (I : Finset (Fin k)) :
    Set.InjOn (restrictCoreFlat (A := A) I) {f | Supported I f} := by
  intro f hf g hg he
  apply le_antisymm
  · exact (restrictCoreFlat_le_iff I hg).mp he.le
  · exact (restrictCoreFlat_le_iff I hf).mp he.ge

/-- Actual core on the product indexed by `Fin I.card`. -/
def restrictedCore (I : Finset (Fin k)) (S : Finset (Flat A)) : Finset (Flat (CoreAlphabet I A)) :=
  (core I S).image (restrictCoreFlat I)

theorem restrictedCore_antichain (I : Finset (Fin k)) {S : Finset (Flat A)}
    (hS : Components.Antichain S) : Components.Antichain (restrictedCore I S) := by
  intro a ha b hb hab
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg (restrictCoreFlat I) (hS f (mem_core.mp hf).1 g (mem_core.mp hg).1
    ((restrictCoreFlat_le_iff I (mem_core.mp hg).2).mp hab))

theorem restrictCoreFlat_dim_zero_iff (I : Finset (Fin k)) {f : Flat A} (hf : Supported I f) :
    (restrictCoreFlat I f).dim = 0 ↔ f.support = I := by
  rw [dim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    apply Finset.Subset.antisymm hf
    intro i hi
    obtain ⟨j, rfl⟩ := coreIndex_surjective I i hi
    rw [mem_support]
    intro he
    exact h j (by simp [free, restrictCoreFlat, he])
  · intro he j hj
    have hpin : f.pin (coreIndex I j) = none := (Finset.mem_filter.mp hj).2
    have hmem : coreIndex I j ∈ f.support := he ▸ coreIndex_mem I j
    exact (mem_support f _).mp hmem hpin

/-- Lemma 2.1's exact cardinality correspondence, for actual smaller-dimensional flats. -/
theorem restrictedCore_point_count (I : Finset (Fin k)) (S : Finset (Flat A)) :
    count (restrictedCore I S) 0 = (S.filter (fun f => f.support = I)).card := by
  have he : Components.layer dim (restrictedCore I S) 0 =
      (S.filter (fun f => f.support = I)).image (restrictCoreFlat I) := by
    ext g
    simp only [Components.layer, Finset.mem_filter, restrictedCore, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hd⟩
      exact ⟨f, ⟨(mem_core.mp hf).1,
        (restrictCoreFlat_dim_zero_iff I (mem_core.mp hf).2).mp hd⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hs⟩, rfl⟩
      have hsup : Supported I f := hs ▸ Finset.Subset.refl I
      exact ⟨⟨f, mem_core.mpr ⟨hf, hsup⟩, rfl⟩,
        (restrictCoreFlat_dim_zero_iff I hsup).mpr hs⟩
  change (Components.layer dim (restrictedCore I S) 0).card = _
  rw [he]
  apply Finset.card_image_iff.mpr
  intro f hf g hg heq
  exact restrictCoreFlat_injective I
    (show Supported I f from (Finset.mem_filter.mp hf).2 ▸ Finset.Subset.refl I)
    (show Supported I g from (Finset.mem_filter.mp hg).2 ▸ Finset.Subset.refl I) heq

/-- Membership agrees with the cylinder representation on every full configuration. -/
theorem restrictedCore_carrier (I : Finset (Fin k)) (S : Finset (Flat A)) (x : Config A) :
    (fun j => x (coreIndex I j)) ∈ unionCarrier (restrictedCore I S) ↔
      x ∈ unionCarrier (core I S) := by
  constructor
  · rintro ⟨g, hg, hx⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨f, hf, ?_⟩
    intro i a ha
    have hi : i ∈ I := (mem_core.mp hf).2 (by simp [ha])
    obtain ⟨j, rfl⟩ := coreIndex_surjective I i hi
    exact hx j a ha
  · rintro ⟨f, hf, hx⟩
    exact ⟨restrictCoreFlat I f, Finset.mem_image.mpr ⟨f, hf, rfl⟩,
      fun j a ha => hx (coreIndex I j) a ha⟩

end GeneralizedKServer.UpperBound.Flat

module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Coordinate flats, finite unions, and canonical components (Lemma 3.2) -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound

universe u v
variable {k : ℕ} {A : Fin k → Type u} {B : Fin k → Type v}

@[ext] structure Flat (A : Fin k → Type u) where
  pin : (i : Fin k) → Option (A i)

namespace Flat

instance : LE (Flat A) := ⟨fun f g => ∀ i a, g.pin i = some a → f.pin i = some a⟩

theorem le_def (f g : Flat A) : f ≤ g ↔ ∀ i a, g.pin i = some a → f.pin i = some a := Iff.rfl

instance : PartialOrder (Flat A) where
  le_refl f := fun _ _ h => h
  le_trans f g h hfg hgh := fun i a ha => hfg i a (hgh i a ha)
  le_antisymm f g hfg hgf := by
    apply Flat.ext
    funext i
    cases hf : f.pin i with
    | some a => exact (hgf i a hf).symm
    | none =>
      cases hg : g.pin i with
      | none => rfl
      | some a => have := hfg i a hg; simp_all

def carrier (f : Flat A) : Set (Config A) := {x | ∀ i a, f.pin i = some a → x i = a}

theorem carrier_mono {f g : Flat A} (h : f ≤ g) : f.carrier ⊆ g.carrier :=
  fun _ hx i a ha => hx i a (h i a ha)

def free (f : Flat A) : Finset (Fin k) := Finset.univ.filter (fun i => f.pin i = none)
def dim (f : Flat A) : ℕ := f.free.card

theorem free_mono {f g : Flat A} (h : f ≤ g) : f.free ⊆ g.free := by
  intro i hi
  have hf : f.pin i = none := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  cases hg : g.pin i with
  | none => rfl
  | some a => have := h i a hg; simp_all

theorem dim_mono {f g : Flat A} (h : f ≤ g) : f.dim ≤ g.dim := Finset.card_le_card (free_mono h)

theorem dim_le (f : Flat A) : f.dim ≤ k := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ.trans (Fintype.card_fin k))

theorem eq_of_le_dim_eq {f g : Flat A} (h : f ≤ g) (hd : f.dim = g.dim) : f = g := by
  have he : f.free = g.free := Finset.eq_of_subset_of_card_le (free_mono h) hd.ge
  apply Flat.ext
  funext i
  cases hg : g.pin i with
  | some a => exact h i a hg
  | none =>
    have hi : i ∈ g.free := by simp [free, hg]
    rw [← he] at hi
    exact (Finset.mem_filter.mp hi).2

theorem dim_lt_of_lt {f g : Flat A} (h : f < g) : f.dim < g.dim := by
  have hm := dim_mono h.le
  by_contra hn
  have he := eq_of_le_dim_eq h.le (by omega)
  exact h.ne he

def unionCarrier (S : Finset (Flat A)) : Set (Config A) := {x | ∃ f ∈ S, x ∈ f.carrier}

def forbidden (S : Finset (Flat A)) (i : Fin k) : Finset (A i) :=
  S.biUnion (fun f => (f.pin i).toFinset)

private theorem pinned_mem_forbidden {S : Finset (Flat A)} {f : Flat A} (hf : f ∈ S)
    (i : Fin k) (a : A i) (ha : f.pin i = some a) : a ∈ forbidden S i := by
  simp only [forbidden, Finset.mem_biUnion]
  exact ⟨f, hf, by simp [ha]⟩

/-- A generic point of a flat avoids every pin not already forced by the flat. -/
theorem exists_generic_point [∀ i, Infinite (A i)] (f : Flat A) (S : Finset (Flat A)) :
    ∃ x : Config A, x ∈ f.carrier ∧ ∀ g ∈ S, x ∈ g.carrier → f ≤ g := by
  let fresh : (i : Fin k) → A i := fun i => (Infinite.exists_notMem_finset (forbidden S i)).choose
  have hfresh (i : Fin k) : fresh i ∉ forbidden S i := (Infinite.exists_notMem_finset (forbidden S i)).choose_spec
  let x : Config A := fun i => (f.pin i).getD (fresh i)
  refine ⟨x, ?_, ?_⟩
  · intro i a ha
    simp [x, ha]
  · intro g hg hx i a ha
    have hxa := hx i a ha
    cases hf : f.pin i with
    | some b =>
      have hba : b = a := by simpa [x, hf] using! hxa
      simp only [hba]
    | none =>
      have hfa : fresh i = a := by simpa [x, hf] using! hxa
      exact False.elim (hfresh i (hfa ▸ pinned_mem_forbidden hg i a ha))

theorem carrier_subset_union_iff [∀ i, Infinite (A i)] (f : Flat A) (S : Finset (Flat A)) :
    f.carrier ⊆ unionCarrier S ↔ ∃ g ∈ S, f ≤ g := by
  constructor
  · intro h
    obtain ⟨x, hx, generic⟩ := exists_generic_point f S
    obtain ⟨g, hg, hxg⟩ := h hx
    exact ⟨g, hg, generic g hg hxg⟩
  · rintro ⟨g, hg, hfg⟩ x hx
    exact ⟨g, hg, carrier_mono hfg hx⟩

theorem carrier_subset_iff [∀ i, Infinite (A i)] (f g : Flat A) :
    f.carrier ⊆ g.carrier ↔ f ≤ g := by
  simpa only [unionCarrier, Finset.mem_singleton, exists_eq_left] using! carrier_subset_union_iff f {g}

def map (q : ∀ i, A i → B i) (f : Flat A) : Flat B := ⟨fun i => (f.pin i).map (q i)⟩

@[simp] theorem map_dim (q : ∀ i, A i → B i) (f : Flat A) : (f.map q).dim = f.dim := by
  unfold dim free map
  congr 2
  funext i
  simp

theorem map_carrier (q : ∀ i, A i → B i) (hq : ∀ i, Function.Surjective (q i)) (f : Flat A) :
    (f.map q).carrier = (fun x : Config A => fun i => q i (x i)) '' f.carrier := by
  ext y
  constructor
  · intro hy
    have hex (i : Fin k) : ∃ a : A i, q i a = y i ∧ ∀ b, f.pin i = some b → a = b := by
      cases hf : f.pin i with
      | none => obtain ⟨a, ha⟩ := hq i (y i); exact ⟨a, ha, by simp⟩
      | some a =>
        refine ⟨a, ?_, ?_⟩
        · exact (hy i (q i a) (by simp [map, hf])).symm
        · intro b hb; simpa [hf] using! hb
    exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec.2,
      funext fun i => (hex i).choose_spec.1⟩
  · rintro ⟨x, hx, rfl⟩ i b hb
    cases hf : f.pin i with
    | none => simp [map, hf] at hb
    | some a =>
      have hqb : q i a = b := by simpa [map, hf] using! hb
      change q i (x i) = b
      rw [hx i a hf, hqb]

end Flat

namespace Components

variable {P : Type u} [PartialOrder P]

def Antichain (S : Finset P) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a = b
def Covers (S T : Finset P) : Prop := ∀ a ∈ S, ∃ b ∈ T, a ≤ b

def canonical (S : Finset P) : Finset P := S.filter (fun a => ∀ b ∈ S, a ≤ b → b ≤ a)

theorem canonical_subset (S : Finset P) : canonical S ⊆ S := Finset.filter_subset _ _

theorem covers_canonical (S : Finset P) : Covers S (canonical S) := by
  intro a ha
  obtain ⟨b, hab, hb⟩ := S.exists_le_maximal ha
  exact ⟨b, Finset.mem_filter.mpr ⟨hb.1, hb.2⟩, hab⟩

theorem canonical_antichain (S : Finset P) : Antichain (canonical S) := by
  intro a ha b hb hab
  exact le_antisymm hab ((Finset.mem_filter.mp ha).2 b (canonical_subset S hb) hab)

theorem Covers.trans {S T U : Finset P} (hST : Covers S T) (hTU : Covers T U) : Covers S U := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := hST a ha
  obtain ⟨c, hc, hbc⟩ := hTU b hb
  exact ⟨c, hc, hab.trans hbc⟩

theorem eq_of_covers {S T : Finset P} (hS : Antichain S) (hT : Antichain T)
    (hST : Covers S T) (hTS : Covers T S) : S = T := by
  have hsub {S T : Finset P} (hS : Antichain S) (hST : Covers S T) (hTS : Covers T S) : S ⊆ T := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hST a ha
    obtain ⟨c, hc, hbc⟩ := hTS b hb
    have hac := hS a ha c hc (hab.trans hbc)
    have hab' : a = b := le_antisymm hab (hac ▸ hbc)
    exact hab' ▸ hb
  exact Finset.Subset.antisymm (hsub hS hST hTS) (hsub hT hTS hST)

end Components

namespace Flat

theorem union_subset_iff [∀ i, Infinite (A i)] (S T : Finset (Flat A)) :
    unionCarrier S ⊆ unionCarrier T ↔ Components.Covers S T := by
  constructor
  · intro h f hf
    apply (carrier_subset_union_iff f T).mp
    intro x hx
    exact h ⟨f, hf, hx⟩
  · intro h x hx
    obtain ⟨f, hf, hxf⟩ := hx
    obtain ⟨g, hg, hfg⟩ := h f hf
    exact ⟨g, hg, carrier_mono hfg hxf⟩

theorem canonical_carrier (S : Finset (Flat A)) : unionCarrier (Components.canonical S) = unionCarrier S := by
  ext x
  constructor
  · rintro ⟨f, hf, hx⟩; exact ⟨f, Components.canonical_subset S hf, hx⟩
  · rintro ⟨f, hf, hx⟩
    obtain ⟨g, hg, hfg⟩ := Components.covers_canonical S f hf
    exact ⟨g, hg, carrier_mono hfg hx⟩

theorem canonical_unique [∀ i, Infinite (A i)] {S T : Finset (Flat A)}
    (hS : Components.Antichain S) (hT : Components.Antichain T)
    (h : unionCarrier S = unionCarrier T) : S = T :=
  Components.eq_of_covers hS hT ((union_subset_iff S T).mp h.subset) ((union_subset_iff T S).mp h.symm.subset)

end Flat
end GeneralizedKServer.UpperBound

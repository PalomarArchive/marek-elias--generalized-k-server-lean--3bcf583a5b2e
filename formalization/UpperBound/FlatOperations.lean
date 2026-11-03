module

public import UpperBound.ComponentProfiles

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Intersections and coordinate images of finite flat unions (Lemma 3.3) -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u v
variable {k : ℕ} {A : Fin k → Type u} {B : Fin k → Type v}
namespace Flat

def Compatible (f g : Flat A) : Prop :=
  ∀ i a b, f.pin i = some a → g.pin i = some b → a = b

def meet (f g : Flat A) : Flat A := ⟨fun i => (f.pin i).or (g.pin i)⟩

theorem meet_le_left (f g : Flat A) : meet f g ≤ f := by
  intro i a ha
  simp [meet, ha]

theorem meet_le_right {f g : Flat A} (h : Compatible f g) : meet f g ≤ g := by
  intro i b hb
  cases hf : f.pin i with
  | none => simp [meet, hf, hb]
  | some a => simp [meet, hf, h i a b hf hb]

theorem compatible_of_mem {f g : Flat A} {x : Config A}
    (hf : x ∈ f.carrier) (hg : x ∈ g.carrier) : Compatible f g := by
  intro i a b ha hb
  exact (hf i a ha).symm.trans (hg i b hb)

theorem meet_carrier {f g : Flat A} (h : Compatible f g) :
    (meet f g).carrier = f.carrier ∩ g.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨carrier_mono (meet_le_left f g) hx, carrier_mono (meet_le_right h) hx⟩
  · rintro x ⟨hf, hg⟩ i a ha
    cases hp : f.pin i with
    | none => exact hg i a (by simpa [meet, hp] using! ha)
    | some b =>
      have hba : b = a := by simpa [meet, hp] using! ha
      exact (hf i b hp).trans hba

def intersections (S T : Finset (Flat A)) : Finset (Flat A) :=
  ((S ×ˢ T).filter (fun p => Compatible p.1 p.2)).image (fun p => meet p.1 p.2)

def inter (S T : Finset (Flat A)) : Finset (Flat A) := Components.canonical (intersections S T)
def image (q : ∀ i, A i → B i) (S : Finset (Flat A)) : Finset (Flat B) :=
  Components.canonical (S.image (map q))

theorem mem_intersections {S T : Finset (Flat A)} {f : Flat A} :
    f ∈ intersections S T ↔ ∃ a ∈ S, ∃ b ∈ T, Compatible a b ∧ meet a b = f := by
  simp only [intersections, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  aesop

theorem inter_covers_left (S T : Finset (Flat A)) : Components.Covers (inter S T) S := by
  intro f hf
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_intersections.mp (Components.canonical_subset _ hf)
  exact ⟨a, ha, meet_le_left a b⟩

theorem inter_covers_right (S T : Finset (Flat A)) : Components.Covers (inter S T) T := by
  intro f hf
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_intersections.mp (Components.canonical_subset _ hf)
  exact ⟨b, hb, meet_le_right hab⟩

theorem inter_carrier (S T : Finset (Flat A)) :
    unionCarrier (inter S T) = unionCarrier S ∩ unionCarrier T := by
  rw [inter, canonical_carrier]
  ext x
  constructor
  · rintro ⟨f, hf, hx⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_intersections.mp hf
    rw [meet_carrier hab] at hx
    exact ⟨⟨a, ha, hx.1⟩, ⟨b, hb, hx.2⟩⟩
  · rintro ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
    have hab := compatible_of_mem hxa hxb
    exact ⟨meet a b, mem_intersections.mpr ⟨a, ha, b, hb, hab, rfl⟩,
      (meet_carrier hab).symm ▸ ⟨hxa, hxb⟩⟩

theorem image_carrier (q : ∀ i, A i → B i) (hq : ∀ i, Function.Surjective (q i))
    (S : Finset (Flat A)) :
    unionCarrier (image q S) = (fun x : Config A => fun i => q i (x i)) '' unionCarrier S := by
  rw [image, canonical_carrier]
  ext y
  constructor
  · rintro ⟨g, hg, hy⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨x, hx, rfl⟩ := (map_carrier q hq f) ▸ hy
    exact ⟨x, ⟨f, hf, hx⟩, rfl⟩
  · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩
    exact ⟨map q f, Finset.mem_image.mpr ⟨f, hf, rfl⟩,
      (map_carrier q hq f).symm ▸ ⟨x, hx, rfl⟩⟩

theorem image_count_le (q : ∀ i, A i → B i) (S : Finset (Flat A)) (d : ℕ) :
    Components.count dim (image q S) d ≤ Components.count dim S d := by
  have hsub : Components.layer dim (image q S) d ⊆ (Components.layer dim S d).image (map q) := by
    intro g hg
    obtain ⟨hgS, hgd⟩ := Finset.mem_filter.mp hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Components.canonical_subset _ hgS)
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, by simpa using! hgd⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

theorem inter_count_le (S T : Finset (Flat A)) (d C : ℕ)
    (hS : (Components.above dim S d).card ≤ C)
    (hT : (Components.above dim T d).card ≤ C) :
    Components.count dim (inter S T) d ≤
      Components.count dim S d + Components.count dim T d + C ^ 2 := by
  let high := (Components.above dim S d ×ˢ Components.above dim T d).image (fun p => meet p.1 p.2)
  have hsub : Components.layer dim (inter S T) d ⊆
      (Components.layer dim S d ∪ Components.layer dim T d) ∪ high := by
    intro f hf
    obtain ⟨hfI, hfd⟩ := Finset.mem_filter.mp hf
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_intersections.mp (Components.canonical_subset _ hfI)
    have hfa : f ≤ a := he ▸ meet_le_left a b
    have hfb : f ≤ b := he ▸ meet_le_right hab
    by_cases had : dim a = d
    · have hfa' : f = a := eq_of_le_dim_eq hfa (hfd.trans had.symm)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfa' ▸ ha, hfd⟩))
    by_cases hbd : dim b = d
    · have hfb' : f = b := eq_of_le_dim_eq hfb (hfd.trans hbd.symm)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfb' ▸ hb, hfd⟩))
    have hda : d < dim a := by have := dim_mono hfa; omega
    have hdb : d < dim b := by have := dim_mono hfb; omega
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha, hda⟩, Finset.mem_filter.mpr ⟨hb, hdb⟩⟩, he⟩)
  calc
    _ ≤ ((Components.layer dim S d ∪ Components.layer dim T d) ∪ high).card := Finset.card_le_card hsub
    _ ≤ (Components.layer dim S d).card + (Components.layer dim T d).card + high.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := by
      have hh : high.card ≤ C ^ 2 := calc
        _ ≤ (Components.above dim S d ×ˢ Components.above dim T d).card := Finset.card_image_le
        _ = (Components.above dim S d).card * (Components.above dim T d).card := Finset.card_product _ _
        _ ≤ C * C := Nat.mul_le_mul hS hT
        _ = C ^ 2 := (pow_two C).symm
      exact Nat.add_le_add_left hh _

theorem inter_count_le_of_above_eq_left (S T : Finset (Flat A)) (d : ℕ)
    (hc : ∀ e, d < e → Components.count dim (inter S T) e = Components.count dim S e) :
    Components.count dim (inter S T) d ≤ Components.count dim S d :=
  Components.count_le_of_above_eq dim dim_lt_of_lt (Components.canonical_antichain _)
    (inter_covers_left S T) d hc

theorem inter_count_le_of_above_eq_right (S T : Finset (Flat A)) (d : ℕ)
    (hc : ∀ e, d < e → Components.count dim (inter S T) e = Components.count dim T e) :
    Components.count dim (inter S T) d ≤ Components.count dim T d :=
  Components.count_le_of_above_eq dim dim_lt_of_lt (Components.canonical_antichain _)
    (inter_covers_right S T) d hc

end Flat
end GeneralizedKServer.UpperBound

module

public import UpperBound.CrossFlats

/-! # Coordinate cores of finite unions of coordinate flats

The core is represented in the original product as a cylinder free outside `I`.
This avoids choosing an enumeration of `I`; restriction to the smaller product
is equivalent. The algebraic identities hold syntactically. Infinite alphabets
are needed only to identify this representation with the universal fiber condition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable

namespace GeneralizedKServer.UpperBound
universe u v

namespace Components
variable {P : Type u} [PartialOrder P]

theorem canonical_filter_upward (S : Finset P) (p : P → Prop)
    (hp : ∀ a b, a ≤ b → p a → p b) :
    canonical (S.filter p) = (canonical S).filter p := by
  ext a
  simp only [canonical, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, hpa⟩, hmax⟩
    exact ⟨⟨ha, fun b hb hab => hmax b ⟨hb, hp a b hab hpa⟩ hab⟩, hpa⟩
  · rintro ⟨⟨ha, hmax⟩, hpa⟩
    exact ⟨⟨ha, hpa⟩, fun b hb hab => hmax b hb.1 hab⟩
end Components

namespace Flat
variable {k : ℕ} {A : Fin k → Type u} {B : Fin k → Type v}

def support (f : Flat A) : Finset (Fin k) := Finset.univ.filter (fun i => f.pin i ≠ none)

def Supported (I : Finset (Fin k)) (f : Flat A) : Prop := f.support ⊆ I

@[simp] theorem mem_support (f : Flat A) (i : Fin k) : i ∈ f.support ↔ f.pin i ≠ none := by
  simp [support]

theorem supported_iff (I : Finset (Fin k)) (f : Flat A) :
    Supported I f ↔ ∀ i, i ∉ I → f.pin i = none := by
  simp only [Supported, Finset.subset_iff, mem_support]
  constructor
  · intro h i hi; by_contra hn; exact hi (h hn)
  · intro h i hi; by_contra hn; exact hi (h i hn)

theorem supported_of_le {I : Finset (Fin k)} {f g : Flat A}
    (hfg : f ≤ g) (hf : Supported I f) : Supported I g := by
  rw [supported_iff] at hf ⊢
  intro i hi
  cases hg : g.pin i with
  | none => rfl
  | some a => have := hfg i a hg; simp [hf i hi] at this

@[simp] theorem support_map (q : ∀ i, A i → B i) (f : Flat A) :
    (f.map q).support = f.support := by
  ext i
  simp [support, map]

@[simp] theorem supported_map (I : Finset (Fin k)) (q : ∀ i, A i → B i) (f : Flat A) :
    Supported I (f.map q) ↔ Supported I f := by simp [Supported]

@[simp] theorem support_meet (f g : Flat A) : (meet f g).support = f.support ∪ g.support := by
  ext i
  cases hf : f.pin i <;> cases hg : g.pin i <;> simp [support, meet, hf, hg]

@[simp] theorem supported_meet (I : Finset (Fin k)) (f g : Flat A) :
    Supported I (meet f g) ↔ Supported I f ∧ Supported I g := by
  simp [Supported, Finset.union_subset_iff]

/-- Cylinder representation of the coordinate core. -/
def core (I : Finset (Fin k)) (S : Finset (Flat A)) : Finset (Flat A) := S.filter (Supported I)

@[simp] theorem mem_core {I : Finset (Fin k)} {S : Finset (Flat A)} {f : Flat A} :
    f ∈ core I S ↔ f ∈ S ∧ Supported I f := Finset.mem_filter

theorem core_antichain {I : Finset (Fin k)} {S : Finset (Flat A)}
    (hS : Components.Antichain S) : Components.Antichain (core I S) :=
  fun a ha b hb hab => hS a (mem_core.mp ha).1 b (mem_core.mp hb).1 hab

theorem core_canonical (I : Finset (Fin k)) (S : Finset (Flat A)) :
    core I (Components.canonical S) = Components.canonical (core I S) :=
  (Components.canonical_filter_upward S (Supported I)
    (fun _ _ hab ha => supported_of_le hab ha)).symm

theorem core_intersections (I : Finset (Fin k)) (S T : Finset (Flat A)) :
    core I (intersections S T) = intersections (core I S) (core I T) := by
  ext f
  simp only [mem_core, mem_intersections]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hs⟩
    obtain ⟨hsa, hsb⟩ := (supported_meet I a b).mp hs
    exact ⟨a, ⟨ha, hsa⟩, b, ⟨hb, hsb⟩, hab, rfl⟩
  · rintro ⟨a, ⟨ha, hsa⟩, b, ⟨hb, hsb⟩, hab, rfl⟩
    exact ⟨⟨a, ha, b, hb, hab, rfl⟩, (supported_meet I a b).mpr ⟨hsa, hsb⟩⟩

/-- Lemma 2.1: cores commute with intersection. -/
theorem core_inter (I : Finset (Fin k)) (S T : Finset (Flat A)) :
    core I (inter S T) = inter (core I S) (core I T) := by
  rw [inter, core_canonical, core_intersections, inter]

theorem core_finset_image (I : Finset (Fin k)) (q : ∀ i, A i → B i) (S : Finset (Flat A)) :
    core I (S.image (map q)) = (core I S).image (map q) := by
  ext f
  simp only [mem_core, Finset.mem_image]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hs⟩
    exact ⟨g, ⟨hg, (supported_map I q g).mp hs⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hs⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, (supported_map I q g).mpr hs⟩

/-- Lemma 2.1: cores commute with coordinate images. Surjectivity is needed
for the semantic image interpretation, but not for this finite-flat identity. -/
theorem core_image (I : Finset (Fin k)) (q : ∀ i, A i → B i) (S : Finset (Flat A)) :
    core I (image q S) = image q (core I S) := by
  rw [image, core_canonical, core_finset_image, image]

def fiber (I : Finset (Fin k)) (x : Config A) : Flat A :=
  ⟨fun i => if i ∈ I then some (x i) else none⟩

@[simp] theorem mem_fiber (I : Finset (Fin k)) (x y : Config A) :
    y ∈ (fiber I x).carrier ↔ ∀ i ∈ I, y i = x i := by
  constructor
  · intro h i hi; exact h i (x i) (by simp [fiber, hi])
  · intro h i a ha
    by_cases hi : i ∈ I
    · have he : x i = a := by simpa [fiber, hi] using ha
      exact (h i hi).trans he
    · simp [fiber, hi] at ha

theorem fiber_le_iff (I : Finset (Fin k)) (x : Config A) (f : Flat A) :
    fiber I x ≤ f ↔ Supported I f ∧ x ∈ f.carrier := by
  constructor
  · intro h
    constructor
    · rw [supported_iff]
      intro i hi
      cases hf : f.pin i with
      | none => rfl
      | some a => have := h i a hf; simp [fiber, hi] at this
    · intro i a ha
      have hh := h i a ha
      by_cases hi : i ∈ I
      · simpa [fiber, hi] using hh
      · simp [fiber, hi] at hh
  · rintro ⟨hs, hx⟩ i a ha
    have hi : i ∈ I := hs (by simp [ha])
    simp [fiber, hi, hx i a ha]

/-- The syntactic filter is exactly the largest cylinder inside the relation. -/
theorem core_carrier [∀ i, Infinite (A i)] (I : Finset (Fin k)) (S : Finset (Flat A))
    (x : Config A) :
    x ∈ unionCarrier (core I S) ↔
      ∀ y : Config A, (∀ i ∈ I, y i = x i) → y ∈ unionCarrier S := by
  rw [show (∀ y : Config A, (∀ i ∈ I, y i = x i) → y ∈ unionCarrier S) ↔
      (fiber I x).carrier ⊆ unionCarrier S from by simp only [Set.subset_def, mem_fiber]]
  rw [carrier_subset_union_iff]
  simp only [unionCarrier, Set.mem_ofPred_eq, mem_core, fiber_le_iff]
  aesop

/-- Canonical components with exact support `I` survive the core unchanged. -/
theorem core_exact_support (I : Finset (Fin k)) (S : Finset (Flat A)) :
    (core I S).filter (fun f => f.support = I) = S.filter (fun f => f.support = I) := by
  ext f
  simp only [Finset.mem_filter, mem_core, Supported]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hf, he⟩; exact ⟨⟨hf, he ▸ Finset.Subset.refl I⟩, he⟩

@[simp] theorem support_hyperplane (p : Sigma A) : (hyperplane p).support = {p.1} := by
  ext i
  by_cases hi : i = p.1
  · subst i; simp [support, hyperplane]
  · simp [support, hyperplane, hi]

/-- At a leaf, taking the core just discards literals outside the retained coordinates. -/
theorem core_cross (I : Finset (Fin k)) (R : Cross A) :
    core I (cross R) = cross (R.filter (fun p => p.1 ∈ I)) := by
  rw [cross, core_canonical, cross]
  congr 1
  ext f
  simp only [mem_core, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hs⟩
    exact ⟨p, ⟨hp, by simpa [Supported] using hs⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hi⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, by simpa [Supported] using hi⟩

/-- Semantic image identity, including the required surjectivity hypothesis. -/
theorem core_image_carrier (I : Finset (Fin k)) (q : ∀ i, A i → B i)
    (hq : ∀ i, Function.Surjective (q i)) (S : Finset (Flat A)) :
    unionCarrier (core I (image q S)) =
      (fun x : Config A => fun i => q i (x i)) '' unionCarrier (core I S) := by
  rw [core_image, image_carrier q hq]

@[simp] theorem core_empty (I : Finset (Fin k)) : core I (∅ : Finset (Flat A)) = ∅ := by
  simp [core]

@[simp] theorem core_univ (S : Finset (Flat A)) : core Finset.univ S = S := by
  simp [core, Supported]

@[simp] theorem core_idempotent (I : Finset (Fin k)) (S : Finset (Flat A)) :
    core I (core I S) = core I S := by ext f; simp

/-- Nested cores retain precisely the intersection of coordinate sets. -/
theorem core_core (I J : Finset (Fin k)) (S : Finset (Flat A)) :
    core I (core J S) = core (I ∩ J) S := by
  ext f
  simp only [mem_core, Supported, Finset.subset_inter_iff]
  tauto

/-- Direct fiber formulation of the image identity, without syntactic core notation. -/
theorem core_fiber_image [∀ i, Infinite (A i)] [∀ i, Infinite (B i)]
    (I : Finset (Fin k)) (q : ∀ i, A i → B i) (hq : ∀ i, Function.Surjective (q i))
    (S : Finset (Flat A)) (y : Config B) :
    (∀ y' : Config B, (∀ i ∈ I, y' i = y i) →
      y' ∈ (fun x : Config A => fun i => q i (x i)) '' unionCarrier S) ↔
    ∃ x : Config A, (fun i => q i (x i)) = y ∧
      ∀ x' : Config A, (∀ i ∈ I, x' i = x i) → x' ∈ unionCarrier S := by
  rw [← image_carrier q hq, ← core_carrier, core_image_carrier I q hq]
  simp only [Set.mem_image, core_carrier]
  aesop

end Flat
end GeneralizedKServer.UpperBound

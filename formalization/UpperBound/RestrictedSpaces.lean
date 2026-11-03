module

public import UpperBound.Lazification

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Restrictions preserve named requests, serving vertices, and exact costs -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.Restricted
universe u
variable {k D : ℕ} {X : Fin k → Type u}

abbrev Space (S : ∀ i, Set (X i)) (i : Fin k) := {x : X i // x ∈ S i}

def liftConfig (S : ∀ i, Set (X i)) (x : Config (Space S)) : Config X := fun i => (x i).val

theorem liftConfig_injective (S : ∀ i, Set (X i)) : Function.Injective (liftConfig S) := by
  intro x y he
  funext i
  exact Subtype.ext (congrFun he i)

def pointEmbedding (S : ∀ i, Set (X i)) : Sigma (Space S) ↪ Sigma X :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) (fun _ => ⟨Subtype.val, Subtype.val_injective⟩)

def liftRequest (S : ∀ i, Set (X i)) (r : Request (Space S) D) : Request X D where
  options := r.options.map (pointEmbedding S)
  nonempty := r.nonempty.map
  card_le := by simpa using! r.card_le

theorem liftRequest_injective (S : ∀ i, Set (X i)) : Function.Injective (liftRequest (D := D) S) := by
  intro r q h
  apply Request.ext
  exact Finset.map_injective (pointEmbedding S) (congrArg Request.options h)

@[simp] theorem serves_lift (S : ∀ i, Set (X i)) (x : Config (Space S)) (r : Request (Space S) D) :
    Serves (liftConfig S x) (liftRequest S r).options ↔ Serves x r.options := by
  constructor
  · rintro ⟨p, hp, hs⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q, hq, Subtype.ext hs⟩
  · rintro ⟨p, hp, hs⟩
    exact ⟨pointEmbedding S p, Finset.mem_map.mpr ⟨p, hp, rfl⟩, congrArg Subtype.val hs⟩

def liftWord (S : ∀ i, Set (X i)) (σ : List (Request (Space S) D)) : List (Request X D) := σ.map (liftRequest S)

def liftTrace (S : ∀ i, Set (X i)) {σ : List (Request (Space S) D)} (P : Trace σ) : Trace (liftWord S σ) where
  path := P.path.map (liftConfig S)
  legal := by
    simpa only [liftWord, List.forall₂_map_left_iff, List.forall₂_map_right_iff, serves_lift] using! P.legal

def SupportedConfig (S : ∀ i, Set (X i)) (x : Config X) : Prop := ∀ i, x i ∈ S i
def SupportedRequest (S : ∀ i, Set (X i)) (r : Request X D) : Prop := ∀ p ∈ r.options, p.2 ∈ S p.1

theorem supported_liftRequest (S : ∀ i, Set (X i)) (r : Request (Space S) D) : SupportedRequest S (liftRequest S r) := by
  rintro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
  exact q.2.property

theorem config_preimage (S : ∀ i, Set (X i)) (x : Config X) (hx : SupportedConfig S x) :
    ∃ y : Config (Space S), liftConfig S y = x := ⟨fun i => ⟨x i, hx i⟩, rfl⟩

theorem request_preimage (S : ∀ i, Set (X i)) (r : Request X D) (hr : SupportedRequest S r) :
    ∃ q : Request (Space S) D, liftRequest S q = r := by
  classical
  let f : r.options → Sigma (Space S) := fun p => ⟨p.val.1, ⟨p.val.2, hr p.val p.property⟩⟩
  let q : Request (Space S) D := {
    options := r.options.attach.image f
    nonempty := r.nonempty.attach.image f
    card_le := (Finset.card_image_le).trans (by simpa using! r.card_le) }
  refine ⟨q, Request.ext ?_⟩
  ext p
  simp only [liftRequest, q, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact t.property
  · intro hp
    exact ⟨f ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩

theorem word_preimage (S : ∀ i, Set (X i)) (σ : List (Request X D))
    (hσ : ∀ r ∈ σ, SupportedRequest S r) : ∃ τ : List (Request (Space S) D), liftWord S τ = σ := by
  induction σ with
  | nil => exact ⟨[], rfl⟩
  | cons r σ ih =>
    obtain ⟨q, hq⟩ := request_preimage S r (hσ r (List.mem_cons_self ..))
    obtain ⟨τ, hτ⟩ := ih (fun t ht => hσ t (List.mem_cons_of_mem _ ht))
    exact ⟨q :: τ, by simp only [liftWord, List.map_cons] at hτ ⊢; rw [hq, hτ]⟩

theorem lazyStep_supported (S : ∀ i, Set (X i)) {x z : Config X} {r : Request X D}
    (hx : SupportedConfig S x) (hr : SupportedRequest S r) (hl : LazyStep x r z) : SupportedConfig S z := by
  classical
  by_cases hs : Serves x r.options
  · rw [hl.1 hs]; exact hx
  · obtain ⟨p, hp, _, rfl⟩ := hl.2 hs
    intro i
    by_cases hi : i = p.1
    · subst i
      simpa using! hr p hp
    · simpa [Function.update_of_ne hi] using! hx i

theorem lazyPath_supported (S : ∀ i, Set (X i)) {s : Config X} {xs : List (Config X)} {σ : List (Request X D)}
    (hl : IsLazyPath s xs σ) (hs : SupportedConfig S s) (hσ : ∀ r ∈ σ, SupportedRequest S r) :
    ∀ x ∈ xs, SupportedConfig S x := by
  induction hl with
  | nil => simp
  | @cons s x xs r σ hstep htail ih =>
    have hx := lazyStep_supported S hs (hσ r (List.mem_cons_self ..)) hstep
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact ih hx (fun t ht => hσ t (List.mem_cons_of_mem _ ht)) y hy

section Metric
variable [∀ i, MetricSpace (X i)]

@[simp] theorem lift_d1 (S : ∀ i, Set (X i)) (x y : Config (Space S)) :
    d1 (liftConfig S x) (liftConfig S y) = d1 x y := rfl

theorem lift_travelCost (S : ∀ i, Set (X i)) (s : Config (Space S)) (xs : List (Config (Space S))) :
    travelCost (liftConfig S s) (xs.map (liftConfig S)) = travelCost s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, travelCost, lift_d1, ih]

@[simp] theorem liftTrace_cost (S : ∀ i, Set (X i)) {σ : List (Request (Space S) D)}
    (P : Trace σ) (s : Config (Space S)) : (liftTrace S P).cost (liftConfig S s) = P.cost s :=
  lift_travelCost S s P.path

end Metric
end GeneralizedKServer.UpperBound.Restricted

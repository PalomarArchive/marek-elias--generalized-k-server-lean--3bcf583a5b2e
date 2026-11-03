module

public import UpperBound.RestrictedPolicies

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite actions encode every lazy causal policy

For width-D crosses an action is an index in Fin D of an offered literal.
Unused indices repeat one legal option. Standard requests have D=k. The action
coordinate at the empty history is immaterial and is included for convenience.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.ActionPolicy
universe u
variable {k D : ℕ} {X : Fin k → Type u}

def option (r : Request X D) (a : Fin D) : r.options :=
  if h : a.val < r.options.card then r.options.equivFin.symm ⟨a.val, h⟩
  else ⟨r.nonempty.choose, r.nonempty.choose_spec⟩

theorem option_surjective (r : Request X D) : Function.Surjective (option r) := by
  intro p
  let j := r.options.equivFin p
  let a : Fin D := ⟨j.val, j.isLt.trans_le r.card_le⟩
  refine ⟨a, ?_⟩
  change (if h : j.val < r.options.card then r.options.equivFin.symm ⟨j.val, h⟩ else _) = p
  rw [dif_pos j.isLt]
  exact r.options.equivFin.symm_apply_apply p

def next (x : Config X) (r : Request X D) (a : Fin D) : Config X :=
  if Serves x r.options then x else Function.update x (option r a).val.1 (option r a).val.2

theorem next_legal (x : Config X) (r : Request X D) (a : Fin D) : Serves (next x r a) r.options := by
  by_cases hs : Serves x r.options
  · simp [next, hs]
  · exact ⟨(option r a).val, (option r a).property, by simp [next, hs]⟩

theorem next_lazy (x : Config X) (r : Request X D) (a : Fin D) : LazyStep x r (next x r a) := by
  constructor
  · intro hs; simp [next, hs]
  · intro hs
    refine ⟨(option r a).val, (option r a).property, ?_, by simp [next, hs]⟩
    intro he
    exact hs ⟨_, (option r a).property, he⟩

def positionRev (s : Config X) (a : List (Request X D) → Fin D) : List (Request X D) → Config X
  | [] => s
  | r :: rev => next (positionRev s a rev) r (a (rev.reverse ++ [r]))

def position (s : Config X) (a : List (Request X D) → Fin D) (hist : List (Request X D)) : Config X :=
  positionRev s a hist.reverse

@[simp] theorem position_nil (s : Config X) (a : List (Request X D) → Fin D) : position s a [] = s := rfl

theorem position_snoc (s : Config X) (a : List (Request X D) → Fin D) (hist : List (Request X D)) (r : Request X D) :
    position s a (hist ++ [r]) = next (position s a hist) r (a (hist ++ [r])) := by
  simp [position, positionRev]

def algorithm (s : Config X) (a : List (Request X D) → Fin D) : OnlineAlg s D where
  pos := position s a
  initial := rfl
  legal hist r := by rw [position_snoc]; exact next_legal _ _ _

theorem algorithm_lazy (s : Config X) (a : List (Request X D) → Fin D) : IsLazy (algorithm s a) := by
  intro hist r
  change LazyStep (position s a hist) r (position s a (hist ++ [r]))
  rw [position_snoc]
  exact next_lazy _ _ _

theorem exists_action (hD : 0 < D) (x z : Config X) (r : Request X D) (hl : LazyStep x r z) :
    ∃ a : Fin D, next x r a = z := by
  by_cases hs : Serves x r.options
  · exact ⟨⟨0, hD⟩, by simp [next, hs, hl.1 hs]⟩
  · obtain ⟨p, hp, _, he⟩ := hl.2 hs
    obtain ⟨a, ha⟩ := option_surjective r ⟨p, hp⟩
    refine ⟨a, ?_⟩
    change (if Serves x r.options then x else Function.update x (option r a).val.1 (option r a).val.2) = z
    rw [if_neg hs, ha]
    exact he.symm

def encodeStep (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A)
    (hist : List (Request X D)) (r : Request X D) : Fin D :=
  (exists_action hD (A.pos hist) (A.pos (hist ++ [r])) r (hA hist r)).choose

theorem encodeStep_spec (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A)
    (hist : List (Request X D)) (r : Request X D) :
    next (A.pos hist) r (encodeStep hD A hA hist r) = A.pos (hist ++ [r]) :=
  (exists_action hD (A.pos hist) (A.pos (hist ++ [r])) r (hA hist r)).choose_spec

def encode (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A)
    (hist : List (Request X D)) : Fin D :=
  match hist.reverse with
  | [] => ⟨0, hD⟩
  | r :: rev => encodeStep hD A hA rev.reverse r

theorem encode_snoc (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A)
    (hist : List (Request X D)) (r : Request X D) : encode hD A hA (hist ++ [r]) = encodeStep hD A hA hist r := by
  simp [encode]

theorem position_encode (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A) (hist : List (Request X D)) :
    position s (encode hD A hA) hist = A.pos hist := by
  induction hist using List.reverseRecOn with
  | nil => exact A.initial.symm
  | append_singleton hist r ih => rw [position_snoc, ih, encode_snoc, encodeStep_spec]

theorem position_congr (s : Config X) (a b : List (Request X D) → Fin D) (hist : List (Request X D)) :
    (∀ τ, τ.IsPrefix hist → a τ = b τ) → position s a hist = position s b hist := by
  induction hist using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton hist r ih =>
    intro hab
    rw [position_snoc, position_snoc, ih (fun τ hτ => hab τ (hτ.trans ⟨[r], rfl⟩)), hab _ (List.prefix_refl _)]

def coordinates (σ : List (Request X D)) : Finset (List (Request X D)) := by
  classical
  exact (Finset.range (σ.length + 1)).image (fun t => σ.take t)

theorem prefix_mem_coordinates {σ τ : List (Request X D)} (h : τ.IsPrefix σ) : τ ∈ coordinates σ := by
  classical
  refine Finset.mem_image.mpr ⟨τ.length, Finset.mem_range.mpr (by have := h.length_le; omega), ?_⟩
  obtain ⟨tail, rfl⟩ := h
  simp

variable [∀ i, MetricSpace (X i)]

theorem cost_encode (hD : 0 < D) {s : Config X} (A : OnlineAlg s D) (hA : IsLazy A) (hist : List (Request X D)) :
    algCost (algorithm s (encode hD A hA)) hist = algCost A hist := by
  have he : (algorithm s (encode hD A hA)).pos = A.pos := funext (position_encode hD A hA)
  unfold algCost
  rw [he]

theorem cost_congr (s : Config X) (a b : List (Request X D) → Fin D) (σ : List (Request X D))
    (hab : ∀ h ∈ coordinates σ, a h = b h) : algCost (algorithm s a) σ = algCost (algorithm s b) σ := by
  unfold algCost historyCost
  apply Finset.sum_congr rfl
  intro t _
  change d1 (position s a (σ.take t)) (position s a (σ.take (t + 1))) = _
  rw [position_congr s a b (σ.take t) (fun τ hτ => hab τ (prefix_mem_coordinates (hτ.trans (List.take_prefix _ _)))),
    position_congr s a b (σ.take (t + 1)) (fun τ hτ => hab τ (prefix_mem_coordinates (hτ.trans (List.take_prefix _ _))))]
  rfl

end GeneralizedKServer.UpperBound.ActionPolicy

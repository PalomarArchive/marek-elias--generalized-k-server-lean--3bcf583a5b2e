module

public import UpperBound.RestrictedSpaces

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Exact offline benchmark equality on every admissible restriction

No finiteness assumption is needed for this equality: offline lazification
places every visited coordinate among the start and offered request points.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound.Restricted
universe u
variable {k D : ℕ} {X : Fin k → Type u}

theorem path_preimage (S : ∀ i, Set (X i)) (xs : List (Config X))
    (hx : ∀ x ∈ xs, SupportedConfig S x) : ∃ ys : List (Config (Space S)), ys.map (liftConfig S) = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := config_preimage S x (hx x (List.mem_cons_self ..))
    obtain ⟨ys, hys⟩ := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp only [List.map_cons, hy, hys]⟩

theorem trace_preimage (S : ∀ i, Set (X i)) {σ : List (Request (Space S) D)} (P : Trace (liftWord S σ))
    (hP : ∀ x ∈ P.path, SupportedConfig S x) : ∃ Q : Trace σ, liftTrace S Q = P := by
  obtain ⟨ys, hys⟩ := path_preimage S P.path hP
  have hlegal := P.legal
  rw [← hys] at hlegal
  have hh : List.Forall₂ (fun x r => Serves x r.options) ys σ := by
    simpa only [liftWord, List.forall₂_map_left_iff, List.forall₂_map_right_iff, serves_lift] using! hlegal
  exact ⟨⟨ys, hh⟩, Trace.ext hys⟩

variable [∀ i, MetricSpace (X i)]

theorem restrict_comparison (S : ∀ i, Set (X i)) (s : Config (Space S))
    (σ : List (Request (Space S) D)) (P : Trace (liftWord S σ)) :
    ∃ Q : Trace σ, Q.cost s ≤ P.cost (liftConfig S s) := by
  obtain ⟨L, hL, hc⟩ := offline_lazification P (liftConfig S s)
  have hs : SupportedConfig S (liftConfig S s) := fun i => (s i).property
  have hword : ∀ r ∈ liftWord S σ, SupportedRequest S r := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    exact supported_liftRequest S q
  obtain ⟨Q, hQ⟩ := trace_preimage S L (lazyPath_supported S hL hs hword)
  refine ⟨Q, ?_⟩
  rw [← hQ, liftTrace_cost] at hc
  exact hc

theorem optimum_eq (S : ∀ i, Set (X i)) (s : Config (Space S)) (σ : List (Request (Space S) D)) :
    optCost (liftConfig S s) (liftWord S σ) = optCost s σ := by
  apply le_antisymm
  · apply le_optCost
    intro P
    exact (optCost_le_trace _ (liftTrace S P)).trans_eq (liftTrace_cost S P s)
  · apply le_optCost
    intro P
    obtain ⟨Q, hQ⟩ := restrict_comparison S s σ P
    exact (optCost_le_trace s Q).trans hQ

/-- Any intermediate restriction containing the start and request points has
the original optimum, whether that restriction is finite or infinite. -/
theorem optimum_eq_of_supported (S : ∀ i, Set (X i)) (s : Config X) (hs : SupportedConfig S s)
    (σ : List (Request X D)) (hσ : ∀ r ∈ σ, SupportedRequest S r) :
    ∃ τ : List (Request (Space S) D), liftWord S τ = σ ∧
      optCost (fun i => (⟨s i, hs i⟩ : Space S i)) τ = optCost s σ := by
  obtain ⟨τ, hτ⟩ := word_preimage S σ hσ
  refine ⟨τ, hτ, ?_⟩
  rw [← hτ]
  exact (optimum_eq S (fun i => ⟨s i, hs i⟩) τ).symm

end GeneralizedKServer.UpperBound.Restricted

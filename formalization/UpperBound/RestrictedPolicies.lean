module

public import UpperBound.RestrictedOffline

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Extending one restricted policy consistently on all supported histories -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.Restricted
universe u
variable {k D : ℕ} {X : Fin k → Type u}

def extendPos (S : ∀ i, Set (X i)) {s : Config (Space S)} (A : OnlineAlg s D)
    (hist : List (Request X D)) : Config X := by
  classical
  exact if h : ∃ τ, liftWord S τ = hist then liftConfig S (A.pos h.choose)
    else (followRequests (liftConfig S s)).pos hist

theorem extendPos_liftWord (S : ∀ i, Set (X i)) {s : Config (Space S)} (A : OnlineAlg s D)
    (τ : List (Request (Space S) D)) : extendPos S A (liftWord S τ) = liftConfig S (A.pos τ) := by
  classical
  have h : ∃ τ', liftWord S τ' = liftWord S τ := ⟨τ, rfl⟩
  have he : h.choose = τ := (List.map_injective_iff.mpr (liftRequest_injective S)) h.choose_spec
  simp only [extendPos, dif_pos h, he]

theorem word_snoc_preimage (S : ∀ i, Set (X i)) (τ : List (Request (Space S) D))
    (hist : List (Request X D)) (r : Request X D) (h : liftWord S τ = hist ++ [r]) :
    ∃ τ' q, τ = τ' ++ [q] ∧ liftWord S τ' = hist ∧ liftRequest S q = r := by
  rcases List.eq_nil_or_concat τ with rfl | ⟨τ', q, rfl⟩
  · simp [liftWord] at h
  · have hh : liftWord S τ' ++ [liftRequest S q] = hist ++ [r] := by
      simpa only [liftWord, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] using! h
    obtain ⟨hτ, hq⟩ := List.append_inj' hh (by simp)
    exact ⟨τ', q, List.concat_eq_append, hτ, List.singleton_inj.mp hq⟩

def extend (S : ∀ i, Set (X i)) {s : Config (Space S)} (A : OnlineAlg s D) : OnlineAlg (liftConfig S s) D where
  pos := extendPos S A
  initial := by
    have hh := extendPos_liftWord S A []
    simpa only [liftWord, List.map_nil, A.initial] using! hh
  legal hist r := by
    classical
    by_cases h : ∃ τ, liftWord S τ = hist ++ [r]
    · obtain ⟨τ, hτ⟩ := h
      obtain ⟨τ', q, rfl, _, rfl⟩ := word_snoc_preimage S τ hist r hτ
      rw [← hτ, extendPos_liftWord]
      exact (serves_lift S _ q).mpr (A.legal τ' q)
    · simp only [extendPos, dif_neg h]
      exact (followRequests _).legal hist r

variable [∀ i, MetricSpace (X i)]

theorem extend_cost (S : ∀ i, Set (X i)) {s : Config (Space S)} (A : OnlineAlg s D)
    (τ : List (Request (Space S) D)) : algCost (extend S A) (liftWord S τ) = algCost A τ := by
  unfold algCost historyCost
  simp only [liftWord, List.length_map, ← List.map_take]
  apply Finset.sum_congr rfl
  intro t _
  change d1 (extendPos S A (liftWord S (τ.take t))) (extendPos S A (liftWord S (τ.take (t + 1)))) = _
  rw [extendPos_liftWord, extendPos_liftWord, lift_d1]

end GeneralizedKServer.UpperBound.Restricted

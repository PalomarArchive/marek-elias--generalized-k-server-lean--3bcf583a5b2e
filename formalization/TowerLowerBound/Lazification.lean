module

public import TowerLowerBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Causal lazification, with domination on every finite prefix

The simulator is always queried on the actual history. A least serving index
fixes all tie breaking. The proof uses the potential `d1 lazy simulated`.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def servingIndex {k : ℕ} (y : Config k) (r : Request k)
    (hy : Serves y r) : Fin k :=
  (Finset.univ.filter fun i => y i = r i).min' (by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, by simp [hi]⟩)

private theorem servingIndex_spec {k : ℕ} (y : Config k) (r : Request k)
    (hy : Serves y r) : y (servingIndex y r hy) = r (servingIndex y r hy) := by
  classical
  unfold servingIndex
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i : Fin k => y i = r i) _)).2

def lazyNext {k : ℕ} (x : Config k) (r : Request k) (y : Config k) : Config k := by
  classical
  exact if Serves x r then x else
    if hy : Serves y r then
      Function.update x (servingIndex y r hy) (r (servingIndex y r hy))
    else x

theorem lazyNext_legal {k : ℕ} (x : Config k) (r : Request k) (y : Config k)
    (hy : Serves y r) : Serves (lazyNext x r y) r := by
  classical
  by_cases hx : Serves x r
  · simp [lazyNext, hx]
  · exact ⟨servingIndex y r hy, by simp [lazyNext, hx, hy]⟩

/-- The one-step potential inequality (L) from the formalization plan. -/
theorem lazyNext_potential {k : ℕ} (x y : Config k) (r : Request k)
    (y' : Config k) (hy' : Serves y' r) :
    d1 x (lazyNext x r y') + d1 (lazyNext x r y') y' ≤
      d1 y y' + d1 x y := by
  classical
  have tri := d1_triangle x y y'
  by_cases hx : Serves x r
  · simpa [lazyNext, hx, add_comm] using! tri
  · have split := d1_update_split x y' (servingIndex y' r hy')
    rw [servingIndex_spec y' r hy'] at split
    rw [lazyNext, if_neg hx, dif_pos hy', split]
    linarith

/-- Recursion on reversed histories gives a structural recursion with a simple
snoc equation in chronological order. -/
def lazyPosRev {k : ℕ} (A : OnlineAlg k) : List (Request k) → Config k
  | [] => zeroConfig k
  | r :: rev => lazyNext (lazyPosRev A rev) r (A.pos (rev.reverse ++ [r]))

def lazyPos {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) : Config k :=
  lazyPosRev A hist.reverse

@[simp] theorem lazyPos_nil {k : ℕ} (A : OnlineAlg k) : lazyPos A [] = zeroConfig k := rfl

theorem lazyPos_snoc {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) (r : Request k) :
    lazyPos A (hist ++ [r]) =
      lazyNext (lazyPos A hist) r (A.pos (hist ++ [r])) := by
  simp [lazyPos, lazyPosRev]

def lazify {k : ℕ} (A : OnlineAlg k) : OnlineAlg k where
  pos := lazyPos A
  initial := lazyPos_nil A
  legal hist r := by rw [lazyPos_snoc]; exact lazyNext_legal _ _ _ (A.legal hist r)

theorem lazify_legal {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) (r : Request k) :
    Serves ((lazify A).pos (hist ++ [r])) r := (lazify A).legal _ _

theorem lazy_stationary {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) (r : Request k)
    (h : Serves ((lazify A).pos hist) r) :
    (lazify A).pos (hist ++ [r]) = (lazify A).pos hist := by
  change lazyPos A (hist ++ [r]) = lazyPos A hist
  change Serves (lazyPos A hist) r at h
  rw [lazyPos_snoc, lazyNext, if_pos h]

/-- Every unserved request changes exactly one coordinate, to its requested point. -/
theorem lazy_step {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) (r : Request k)
    (h : ¬ Serves ((lazify A).pos hist) r) :
    ∃ i : Fin k, (lazify A).pos hist i ≠ r i ∧
      (lazify A).pos (hist ++ [r]) = Function.update ((lazify A).pos hist) i (r i) := by
  refine ⟨servingIndex (A.pos (hist ++ [r])) r (A.legal _ _), ?_, ?_⟩
  · intro hi; exact h ⟨_, hi⟩
  · change lazyPos A (hist ++ [r]) = _
    change ¬ Serves (lazyPos A hist) r at h
    rw [lazyPos_snoc, lazyNext, if_neg h, dif_pos (A.legal _ _)]
    rfl

def IsLazy {k : ℕ} (A : OnlineAlg k) : Prop :=
  ∀ hist r,
    (Serves (A.pos hist) r → A.pos (hist ++ [r]) = A.pos hist) ∧
    (¬ Serves (A.pos hist) r → ∃ i, A.pos hist i ≠ r i ∧
      A.pos (hist ++ [r]) = Function.update (A.pos hist) i (r i))

theorem lazify_isLazy {k : ℕ} (A : OnlineAlg k) : IsLazy (lazify A) :=
  fun hist r => ⟨lazy_stationary A hist r, lazy_step A hist r⟩

theorem lazify_cost_potential {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) :
    algCost (lazify A) hist + d1 ((lazify A).pos hist) (A.pos hist) ≤ algCost A hist := by
  induction hist using List.reverseRecOn with
  | nil => simp [algCost, lazify, A.initial]
  | append_singleton hist r ih =>
    have step := lazyNext_potential (lazyPos A hist) (A.pos hist) r
      (A.pos (hist ++ [r])) (A.legal _ _)
    rw [← lazyPos_snoc] at step
    simp only [algCost, historyCost_snoc] at ih ⊢
    change historyCost (lazyPos A) hist + d1 (lazyPos A hist) (lazyPos A (hist ++ [r])) +
      d1 (lazyPos A (hist ++ [r])) (A.pos (hist ++ [r])) ≤ _
    change historyCost (lazyPos A) hist + d1 (lazyPos A hist) (A.pos hist) ≤ _ at ih
    linarith

theorem lazify_cost_le {k : ℕ} (A : OnlineAlg k) (hist : List (Request k)) :
    algCost (lazify A) hist ≤ algCost A hist := by
  have hp := lazify_cost_potential A hist
  have hn := d1_nonneg ((lazify A).pos hist) (A.pos hist)
  linarith

theorem lazify_prefix_cost_le {k : ℕ} (A : OnlineAlg k)
    (hist : List (Request k)) (n : ℕ) :
    algCost (lazify A) (hist.take n) ≤ algCost A (hist.take n) :=
  lazify_cost_le A _

/-- The same finite supports work even when the simulated algorithm leaves them. -/
theorem lazy_support {k : ℕ} (A : OnlineAlg k) (M : Fin k → Finset ℝ)
    (hzero : ∀ i, 0 ∈ M i) (hist : List (Request k)) (hs : AllRequestsIn M hist) :
    InSupport M ((lazify A).pos hist) := by
  classical
  induction hist using List.reverseRecOn with
  | nil => simpa [lazify, InSupport, zeroConfig] using! hzero
  | append_singleton hist r ih =>
    have hh : AllRequestsIn M hist := fun s hs' => hs s (by simp [hs'])
    have hr : InSupport M r := hs r (by simp)
    have old := ih hh
    by_cases h : Serves ((lazify A).pos hist) r
    · rw [lazy_stationary A hist r h]; exact old
    · obtain ⟨i, _, move⟩ := lazy_step A hist r h
      rw [move]
      intro j
      by_cases hj : j = i
      · subst j; simpa using! hr i
      · simpa [Function.update_of_ne hj] using! old j

theorem lazy_trace_support {k : ℕ} (A : OnlineAlg k) (M : Fin k → Finset ℝ)
    (hzero : ∀ i, 0 ∈ M i) (hist : List (Request k)) (hs : AllRequestsIn M hist) :
    (onlineTrace (lazify A) hist).Supported M := by
  intro t
  exact lazy_support A M hzero _ (hs.take t.val)

end GeneralizedKServer.TowerLowerBound

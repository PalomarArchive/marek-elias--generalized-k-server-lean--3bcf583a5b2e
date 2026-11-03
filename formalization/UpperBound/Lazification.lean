module

public import UpperBound.Trace

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Lazification for arbitrary coordinate metrics and prescribed starts

The simulator sees the actual request history. On a miss, one original coordinate
is synchronized with a serving virtual coordinate. The same one-step inequality
also lazifies offline traces, with no displacement or additive charge at time zero.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound

universe u
variable {k D : ℕ} {X : Fin k → Type u}

def servingOption (y : Config X) (r : Request X D) (hy : Serves y r.options) : Sigma X :=
  hy.choose

private theorem servingOption_spec (y : Config X) (r : Request X D) (hy : Serves y r.options) :
    servingOption y r hy ∈ r.options ∧ y (servingOption y r hy).1 = (servingOption y r hy).2 :=
  hy.choose_spec

def lazyNext (x : Config X) (r : Request X D) (y : Config X) : Config X := by
  classical
  exact if Serves x r.options then x else
    if hy : Serves y r.options then
      Function.update x (servingOption y r hy).1 (y (servingOption y r hy).1)
    else x

theorem lazyNext_legal (x : Config X) (r : Request X D) (y : Config X)
    (hy : Serves y r.options) : Serves (lazyNext x r y) r.options := by
  classical
  by_cases hx : Serves x r.options
  · simp [lazyNext, hx]
  · refine ⟨servingOption y r hy, (servingOption_spec y r hy).1, ?_⟩
    simpa [lazyNext, hx, hy] using! (servingOption_spec y r hy).2

def LazyStep (x : Config X) (r : Request X D) (z : Config X) : Prop :=
  (Serves x r.options → z = x) ∧
  (¬ Serves x r.options → ∃ p ∈ r.options, x p.1 ≠ p.2 ∧ z = Function.update x p.1 p.2)

theorem lazyNext_step (x : Config X) (r : Request X D) (y : Config X)
    (hy : Serves y r.options) : LazyStep x r (lazyNext x r y) := by
  classical
  constructor
  · intro hx; simp [lazyNext, hx]
  · intro hx
    obtain ⟨hp, heq⟩ := servingOption_spec y r hy
    refine ⟨servingOption y r hy, hp, ?_, ?_⟩
    · intro h; exact hx ⟨_, hp, h⟩
    · simp [lazyNext, hx, hy, heq]

def lazyPosRev {s : Config X} (A : OnlineAlg s D) : List (Request X D) → Config X
  | [] => s
  | r :: rev => lazyNext (lazyPosRev A rev) r (A.pos (rev.reverse ++ [r]))

def lazyPos {s : Config X} (A : OnlineAlg s D) (hist : List (Request X D)) : Config X :=
  lazyPosRev A hist.reverse

@[simp] theorem lazyPos_nil {s : Config X} (A : OnlineAlg s D) : lazyPos A [] = s := rfl

theorem lazyPos_snoc {s : Config X} (A : OnlineAlg s D) (hist : List (Request X D))
    (r : Request X D) :
    lazyPos A (hist ++ [r]) = lazyNext (lazyPos A hist) r (A.pos (hist ++ [r])) := by
  simp [lazyPos, lazyPosRev]

def lazify {s : Config X} (A : OnlineAlg s D) : OnlineAlg s D where
  pos := lazyPos A
  initial := lazyPos_nil A
  legal hist r := by rw [lazyPos_snoc]; exact lazyNext_legal _ _ _ (A.legal hist r)

def IsLazy {s : Config X} (A : OnlineAlg s D) : Prop :=
  ∀ hist r, LazyStep (A.pos hist) r (A.pos (hist ++ [r]))

theorem lazify_isLazy {s : Config X} (A : OnlineAlg s D) : IsLazy (lazify A) := by
  intro hist r
  change LazyStep (lazyPos A hist) r (lazyPos A (hist ++ [r]))
  rw [lazyPos_snoc]
  exact lazyNext_step _ _ _ (A.legal hist r)

/-- The offline simulator is a structural recursion over a finite trace. -/
def lazyPath (s : Config X) : List (Config X) → List (Request X D) → List (Config X)
  | x :: xs, r :: σ =>
    let z := lazyNext s r x
    z :: lazyPath z xs σ
  | _, _ => []

theorem lazyPath_legal {xs : List (Config X)} {σ : List (Request X D)}
    (h : List.Forall₂ (fun x r => Serves x r.options) xs σ) (s : Config X) :
    List.Forall₂ (fun x r => Serves x r.options) (lazyPath s xs σ) σ := by
  induction h generalizing s with
  | nil => exact .nil
  | cons hx h ih => exact .cons (lazyNext_legal _ _ _ hx) (ih _)

inductive IsLazyPath : Config X → List (Config X) → List (Request X D) → Prop
  | nil (s) : IsLazyPath s [] []
  | cons {s x xs r σ} : LazyStep s r x → IsLazyPath x xs σ → IsLazyPath s (x :: xs) (r :: σ)

theorem lazyPath_isLazy {xs : List (Config X)} {σ : List (Request X D)}
    (h : List.Forall₂ (fun x r => Serves x r.options) xs σ) (s : Config X) :
    IsLazyPath s (lazyPath s xs σ) σ := by
  induction h generalizing s with
  | nil => exact .nil s
  | cons hx h ih => exact .cons (lazyNext_step _ _ _ hx) (ih _)

def Trace.lazify {σ : List (Request X D)} (P : Trace σ) (s : Config X) : Trace σ :=
  ⟨lazyPath s P.path σ, lazyPath_legal P.legal s⟩

section Metric
variable [∀ i, MetricSpace (X i)]

/-- The source's one-step potential inequality, for arbitrary original metrics. -/
theorem lazyNext_potential (x y : Config X) (r : Request X D) (y' : Config X)
    (hy' : Serves y' r.options) :
    d1 x (lazyNext x r y') + d1 (lazyNext x r y') y' ≤ d1 y y' + d1 x y := by
  classical
  have tri := d1_triangle x y y'
  by_cases hx : Serves x r.options
  · simpa [lazyNext, hx, add_comm] using! tri
  · rw [lazyNext, if_neg hx, dif_pos hy', d1_update_split]
    linarith

theorem lazify_cost_potential {s : Config X} (A : OnlineAlg s D) (hist : List (Request X D)) :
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

theorem lazify_cost_le {s : Config X} (A : OnlineAlg s D) (hist : List (Request X D)) :
    algCost (lazify A) hist ≤ algCost A hist := by
  have := lazify_cost_potential A hist
  have := d1_nonneg ((lazify A).pos hist) (A.pos hist)
  linarith

theorem lazify_strictCompetitive {s : Config X} {A : OnlineAlg s D} {c : ℝ}
    (hA : StrictCompetitive A c) : StrictCompetitive (lazify A) c :=
  fun σ P => (lazify_cost_le A σ).trans (hA σ P)

theorem lazyPath_potential {xs : List (Config X)} {σ : List (Request X D)}
    (h : List.Forall₂ (fun x r => Serves x r.options) xs σ) (s v : Config X) :
    travelCost s (lazyPath s xs σ) +
      d1 (travelEnd s (lazyPath s xs σ)) (travelEnd v xs) ≤ travelCost v xs + d1 s v := by
  induction h generalizing s v with
  | nil => simp [lazyPath, travelCost, travelEnd]
  | @cons x r xs σ hx h ih =>
    have step := lazyNext_potential s v r x hx
    have tail := ih (lazyNext s r x) x
    simp only [lazyPath, travelCost, travelEnd] at tail ⊢
    linarith

theorem Trace.lazify_cost_le {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    (P.lazify s).cost s ≤ P.cost s := by
  have h := lazyPath_potential P.legal s s
  have hn := d1_nonneg (travelEnd s (lazyPath s P.path σ)) (travelEnd s P.path)
  simp only [d1_self, add_zero] at h
  change travelCost s (lazyPath s P.path σ) ≤ travelCost s P.path
  linarith

theorem offline_lazification {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    ∃ Q : Trace σ, IsLazyPath s Q.path σ ∧ Q.cost s ≤ P.cost s :=
  ⟨P.lazify s, lazyPath_isLazy P.legal s, P.lazify_cost_le s⟩

end Metric
end GeneralizedKServer.UpperBound

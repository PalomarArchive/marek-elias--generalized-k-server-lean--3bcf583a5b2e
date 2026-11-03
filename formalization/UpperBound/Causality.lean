module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Interface for the later law converters

`L` will be the type of full joint configuration laws from checkpoint 2. A fixed
rule receives only its state, the current request, and the currently supplied
law. Hidden realizations, future laws, and chosen comparison couplings are not
inputs. This module proves causality, not a probabilistic conversion estimate.
-/

namespace GeneralizedKServer.UpperBound

universe u v w
variable {k D : ℕ} {X : Fin k → Type u} {L : Type v} {S : Type w}

structure CausalRule (X : Fin k → Type u) (D : ℕ) (L : Type v) (S : Type w) where
  initial : S
  step : S → Request X D → L → S × Config X

def CausalRule.runRev (R : CausalRule X D L S) (s : Config X)
    (supply : List (Request X D) → L) : List (Request X D) → S × Config X
  | [] => (R.initial, s)
  | r :: rev => R.step (R.runRev s supply rev).1 r (supply (rev.reverse ++ [r]))

def CausalRule.run (R : CausalRule X D L S) (s : Config X)
    (supply : List (Request X D) → L) (hist : List (Request X D)) : S × Config X :=
  R.runRev s supply hist.reverse

@[simp] theorem CausalRule.run_nil (R : CausalRule X D L S) (s : Config X)
    (supply : List (Request X D) → L) : R.run s supply [] = (R.initial, s) := rfl

theorem CausalRule.run_snoc (R : CausalRule X D L S) (s : Config X)
    (supply : List (Request X D) → L) (hist : List (Request X D)) (r : Request X D) :
    R.run s supply (hist ++ [r]) = R.step (R.run s supply hist).1 r (supply (hist ++ [r])) := by
  simp [CausalRule.run, CausalRule.runRev]

/-- Changing supplied laws off the observed prefixes has no effect. -/
theorem CausalRule.run_eq_of_prefix_eq (R : CausalRule X D L S) (s : Config X)
    (μ ν : List (Request X D) → L) (hist : List (Request X D))
    (h : ∀ τ, τ.IsPrefix hist → μ τ = ν τ) : R.run s μ hist = R.run s ν hist := by
  induction hist using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist r ih =>
    rw [R.run_snoc, R.run_snoc,
      ih (fun τ hτ => h τ (hτ.trans (List.prefix_append hist [r]))),
      h _ (List.prefix_refl _)]

/-- Service is required on every actual prefix, including zero-probability ones. -/
def CausalRule.toOnlineAlg (R : CausalRule X D L S) (s : Config X)
    (supply : List (Request X D) → L)
    (legal : ∀ hist r, Serves (R.run s supply (hist ++ [r])).2 r.options) : OnlineAlg s D where
  pos hist := (R.run s supply hist).2
  initial := rfl
  legal := legal

end GeneralizedKServer.UpperBound

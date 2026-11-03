module

public import UpperBound.BudgetRestart
public import UpperBound.Target

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A single strict online policy from uniformly competitive horizon policies

The fold processes only the observed history. Its accounting includes every
return to the original start; rejected candidate responses cause no movement.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound.BudgetRemoval
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {s : Config X} {C δ : ℝ}

def run (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (hist : List (Request X D)) : State F δ :=
  hist.foldl (fun a r => (stepResult F hC hδ hgap a r).next) none

@[simp] theorem run_nil (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) : run F hC hδ hgap [] = none := rfl

theorem run_snoc (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (hist : List (Request X D)) (r : Request X D) :
    run F hC hδ hgap (hist ++ [r]) = (stepResult F hC hδ hgap (run F hC hδ hgap hist) r).next := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem run_invariant (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (hist : List (Request X D)) :
    Invariant F δ hist (run F hC hδ hgap hist) := by
  induction hist using List.reverseRecOn with
  | nil => trivial
  | append_singleton hist r ih =>
    rw [run_snoc]
    exact (stepResult F hC hδ hgap _ r).invariant hist ih

theorem run_cost (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (hist : List (Request X D)) :
    historyCost (fun h => place F δ (run F hC hδ hgap h)) hist ≤ total (run F hC hδ hgap hist) := by
  induction hist using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton hist r ih =>
    rw [historyCost_snoc, run_snoc]
    have hc := (stepResult F hC hδ hgap (run F hC hδ hgap hist) r).charge
    linarith

def algorithm (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) : OnlineAlg s D where
  pos hist := place F δ (run F hC hδ hgap hist)
  initial := rfl
  legal hist r := by rw [run_snoc]; exact (stepResult F hC hδ hgap _ r).service

theorem algorithm_bound (F : Family s D C) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (hist : List (Request X D)) :
    algCost (algorithm F (by linarith) hδ hgap) hist ≤ 6 * C * optCost s hist :=
  (run_cost F (by linarith) hδ hgap hist).trans
    (invariant_bound F δ hC hist _ (run_invariant F (by linarith) hδ hgap hist))

theorem from_family (F : Family s D C) (hC : 1 ≤ C) :
    ∃ A : OnlineAlg s D, StrictCompetitive A (6 * C) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap (X := X)
  refine ⟨algorithm F (by linarith) hδ hgap, ?_⟩
  apply (strictCompetitive_iff_optCost _ _ (by positivity)).mpr
  exact algorithm_bound F hC hδ hgap

/-- The horizon policies are chosen once, before any request word. -/
theorem remove_horizon (s : Config X) (hC : 1 ≤ C)
    (h : HorizonTarget s D C) : InstanceTarget s D (6 * C) := by
  let F : Family s D C := {
    policy := fun N => (h N).choose.extend
    bound := fun N hist hlen =>
      (horizon_strictCompetitive_iff_optCost _ C (by linarith)).mp
        (h N).choose_spec hist hlen }
  exact from_family F hC

end GeneralizedKServer.UpperBound.BudgetRemoval

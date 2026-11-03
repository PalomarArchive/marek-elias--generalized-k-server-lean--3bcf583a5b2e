module

public import UpperBound.BudgetSteps

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Rejected responses, charged returns, and successful reconsideration -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.BudgetRemoval
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {s : Config X} {C δ : ℝ}

def restartResult (F : Family s D C) (hC : 0 < C) (δ : ℝ) (a : Active F δ) (r : Request X D)
    (b : ℝ) (hb : 2 * a.budget ≤ b) (fed : List (Request X D)) (hsub : fed.Sublist [r])
    (hserv : Serves (F.place δ b fed) r.options)
    (hsteps : (fed.length : ℝ) * δ ≤ F.cost δ b fed) (hcap : F.cost δ b fed ≤ C * b)
    (hcert : ∀ hist, Invariant F δ hist (some a) → b ≤ 2 * optCost s (hist ++ [r])) :
    StepResult F δ (some a) r := by
  let ret := d1 (F.place δ a.budget a.fed) s
  have hr : ret ≤ F.cost δ a.budget a.fed := return_cost F δ a
  have hbp := a.budget_pos
  let next : Active F δ := {
    base := a.base
    budget := b
    total := a.total + ret + F.cost δ b fed
    base_pos := a.base_pos
    base_le_budget := a.base_le_budget.trans (by linarith)
    fed := fed
    steps := hsteps
    cap := hcap }
  refine ⟨some next, hserv, ?_, ?_⟩
  · have hh := (d1_triangle (F.place δ a.budget a.fed) s (F.place δ b fed)).trans
      (add_le_add_right (algCost_endpoint (F.policy (horizon C δ b)) fed) ret)
    change d1 (F.place δ a.budget a.fed) (F.place δ b fed) ≤
      a.total + ret + F.cost δ b fed - a.total
    change d1 (F.place δ a.budget a.fed) (F.place δ b fed) ≤ ret + F.cost δ b fed at hh
    linarith
  · intro hist ha
    refine ⟨hsub.trans (List.sublist_append_right hist [r]), ha.2.1.trans (optCost_prefix s hist [r]),
      Or.inr (hcert hist ha), ?_⟩
    have ht := ha.2.2.2
    have hc := a.cap
    have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * C by positivity)
    change a.total + ret + F.cost δ b fed ≤ 2 * C * (b - a.base) + F.cost δ b fed
    nlinarith

omit [∀ i, Fintype (X i)] in
theorem pending_abort (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ) (a : Active F δ) (r : Request X D)
    (hbad : C * a.budget < F.cost δ a.budget (a.fed ++ [r]))
    (hist : List (Request X D)) (ha : Invariant F δ hist (some a)) : a.budget < optCost s (hist ++ [r]) :=
  F.abort hC δ a.budget _ _ (ha.1.append (List.Sublist.refl [r]))
    (by have hn := active_length F hδ a; simp only [List.length_append, List.length_singleton]; omega) hbad

def restartEmpty (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ) (a : Active F δ) (r : Request X D)
    (hbad : C * a.budget < F.cost δ a.budget (a.fed ++ [r])) (hserv : Serves s r.options) :
    StepResult F δ (some a) r :=
  restartResult F hC δ a r (2 * a.budget) le_rfl [] (List.nil_sublist _)
    (by simpa using! hserv) (by simp) (by simp; have := a.budget_pos; positivity)
    (fun hist ha => mul_le_mul_of_nonneg_left (pending_abort F hC hδ a r hbad hist ha).le (by norm_num))

def restartFresh (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (a : Active F δ) (r : Request X D)
    (hbad : C * a.budget < F.cost δ a.budget (a.fed ++ [r])) (hmiss : ¬ Serves s r.options) :
    StepResult F δ (some a) r := by
  let b := restartBudget F hC δ a.budget a.budget_pos r
  refine restartResult F hC δ a r b (restartBudget_ge F hC δ a.budget a.budget_pos r)
    [r] (List.Sublist.refl _) ((F.policy _).legal [] r) ?_ (restartBudget_cap F hC δ a.budget a.budget_pos r) ?_
  · have hh := miss_gap F δ hgap b [] r (by simpa using! hmiss)
    simpa only [List.length_singleton, Nat.cast_one, one_mul, Family.cost, algCost_singleton,
      Family.place_nil, List.nil_append] using! hh
  · intro hist ha
    exact restartBudget_certificate F hC δ a.budget a.budget_pos r
      (pending_abort F hC hδ a r hbad hist ha) (optCost_sublist s (List.sublist_append_right hist [r]))

def stepResult (F : Family s D C) (hC : 0 < C) (hδ : 0 < δ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (a : State F δ) (r : Request X D) : StepResult F δ a r := by
  cases a with
  | none =>
    by_cases hs : Serves s r.options
    · exact stay F δ none r hs
    · exact firstMiss F δ hgap r hs
  | some a =>
    by_cases hs : Serves (F.place δ a.budget a.fed) r.options
    · exact stay F δ (some a) r hs
    · by_cases hc : F.cost δ a.budget (a.fed ++ [r]) ≤ C * a.budget
      · exact accept F δ hgap a r hs hc
      · by_cases hstart : Serves s r.options
        · exact restartEmpty F hC hδ a r (lt_of_not_ge hc) hstart
        · exact restartFresh F hC hδ hgap a r (lt_of_not_ge hc) hstart

end GeneralizedKServer.UpperBound.BudgetRemoval

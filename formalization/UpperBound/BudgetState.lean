module

public import UpperBound.BudgetSearch

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Restart state and its accounting invariant -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.BudgetRemoval
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable {s : Config X} {C δ : ℝ}

structure Active (F : Family s D C) (δ : ℝ) where
  base : ℝ
  budget : ℝ
  total : ℝ
  base_pos : 0 < base
  base_le_budget : base ≤ budget
  fed : List (Request X D)
  steps : (fed.length : ℝ) * δ ≤ F.cost δ budget fed
  cap : F.cost δ budget fed ≤ C * budget

theorem Active.budget_pos {F : Family s D C} (a : Active F δ) : 0 < a.budget :=
  a.base_pos.trans_le a.base_le_budget

abbrev State (F : Family s D C) (δ : ℝ) := Option (Active F δ)

def place (F : Family s D C) (δ : ℝ) : State F δ → Config X
  | none => s
  | some a => F.place δ a.budget a.fed

def total {F : Family s D C} {δ : ℝ} : State F δ → ℝ
  | none => 0
  | some a => a.total

def Invariant (F : Family s D C) (δ : ℝ) (hist : List (Request X D)) : State F δ → Prop
  | none => True
  | some a => a.fed.Sublist hist ∧ a.base ≤ optCost s hist ∧
      (a.budget = a.base ∨ a.budget ≤ 2 * optCost s hist) ∧
      a.total ≤ 2 * C * (a.budget - a.base) + F.cost δ a.budget a.fed

theorem invariant_mono (F : Family s D C) (δ : ℝ) {hist hist' : List (Request X D)}
    (h : hist.Sublist hist') (a : State F δ) (ha : Invariant F δ hist a) : Invariant F δ hist' a := by
  cases a with
  | none => trivial
  | some a =>
    obtain ⟨hsub, hb, hbud, htotal⟩ := ha
    refine ⟨hsub.trans h, hb.trans (optCost_sublist s h), ?_, htotal⟩
    rcases hbud with he | he
    · exact Or.inl he
    · exact Or.inr (he.trans (mul_le_mul_of_nonneg_left (optCost_sublist s h) (by norm_num)))

theorem active_length (F : Family s D C) (hδ : 0 < δ) (a : Active F δ) :
    a.fed.length < horizon C δ a.budget := length_lt_horizon C δ a.budget _ hδ _ a.steps a.cap

theorem return_cost (F : Family s D C) (δ : ℝ) (a : Active F δ) :
    d1 (place F δ (some a)) s ≤ F.cost δ a.budget a.fed := by
  rw [d1_comm]
  exact algCost_endpoint _ _

theorem miss_gap (F : Family s D C) (δ : ℝ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (b : ℝ) (fed : List (Request X D)) (r : Request X D)
    (hmiss : ¬ Serves (F.place δ b fed) r.options) :
    δ ≤ d1 (F.place δ b fed) (F.place δ b (fed ++ [r])) := by
  apply hgap
  intro he
  apply hmiss
  rw [he]
  exact (F.policy _).legal fed r

theorem invariant_bound (F : Family s D C) (δ : ℝ) (hC : 1 ≤ C) (hist : List (Request X D))
    (a : State F δ) (ha : Invariant F δ hist a) : total a ≤ 6 * C * optCost s hist := by
  have hC0 : 0 ≤ C := by linarith
  have ho := optCost_nonneg s hist
  cases a with
  | none => change 0 ≤ _; positivity
  | some a =>
    obtain ⟨_, hb, hbud, htotal⟩ := ha
    have hcap := a.cap
    have hbase := mul_nonneg hC0 a.base_pos.le
    change a.total ≤ _
    rcases hbud with he | he
    · rw [he] at htotal hcap
      have hh := mul_le_mul_of_nonneg_left hb hC0
      have hco := mul_nonneg hC0 ho
      nlinarith
    · have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 3 * C by positivity)
      nlinarith

structure StepResult (F : Family s D C) (δ : ℝ) (a : State F δ) (r : Request X D) where
  next : State F δ
  service : Serves (place F δ next) r.options
  charge : d1 (place F δ a) (place F δ next) ≤ total next - total a
  invariant : ∀ hist, Invariant F δ hist a → Invariant F δ (hist ++ [r]) next

end GeneralizedKServer.UpperBound.BudgetRemoval

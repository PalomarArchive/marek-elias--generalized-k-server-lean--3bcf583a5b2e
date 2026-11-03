module

public import UpperBound.BudgetState

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Stay, initialize, and accept a fed miss under the current cap -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.BudgetRemoval
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {s : Config X} {C δ : ℝ}

def stay (F : Family s D C) (δ : ℝ) (a : State F δ) (r : Request X D)
    (h : Serves (place F δ a) r.options) : StepResult F δ a r where
  next := a
  service := h
  charge := by simp only [d1_self, sub_self, le_refl]
  invariant hist ha := invariant_mono F δ (List.sublist_append_left hist [r]) a ha

def firstMiss (F : Family s D C) (δ : ℝ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y)
    (r : Request X D) (hmiss : ¬ Serves s r.options) : StepResult F δ none r := by
  let b := optCost s [r]
  have hb : 0 < b := first_miss_opt_pos s r hmiss
  have hsteps : (1 : ℝ) * δ ≤ F.cost δ b [r] := by
    have h := miss_gap F δ hgap b [] r (by simpa using! hmiss)
    simpa only [Family.cost, algCost_singleton, Family.place_nil, List.nil_append, one_mul] using! h
  let a : Active F δ := {
    base := b
    budget := b
    total := F.cost δ b [r]
    base_pos := hb
    base_le_budget := le_rfl
    fed := [r]
    steps := by simpa only [List.length_singleton, Nat.cast_one] using! hsteps
    cap := F.singleton_bound δ b r }
  refine ⟨some a, (F.policy _).legal [] r, ?_, ?_⟩
  · change d1 s (F.place δ b [r]) ≤ F.cost δ b [r] - 0
    simp only [Family.cost, algCost_singleton, sub_zero]
    exact le_rfl
  · intro hist _
    refine ⟨List.sublist_append_right hist [r], optCost_sublist s (List.sublist_append_right hist [r]), Or.inl rfl, ?_⟩
    change F.cost δ b [r] ≤ 2 * C * (b - b) + F.cost δ b [r]
    ring_nf
    exact le_rfl

def accept (F : Family s D C) (δ : ℝ)
    (hgap : ∀ x y : Config X, x ≠ y → δ ≤ d1 x y) (a : Active F δ) (r : Request X D)
    (hmiss : ¬ Serves (F.place δ a.budget a.fed) r.options)
    (hcap : F.cost δ a.budget (a.fed ++ [r]) ≤ C * a.budget) : StepResult F δ (some a) r := by
  let move := d1 (F.place δ a.budget a.fed) (F.place δ a.budget (a.fed ++ [r]))
  have hc : F.cost δ a.budget (a.fed ++ [r]) = F.cost δ a.budget a.fed + move := algCost_snoc _ _ _
  let b : Active F δ := {
    base := a.base
    budget := a.budget
    total := a.total + move
    base_pos := a.base_pos
    base_le_budget := a.base_le_budget
    fed := a.fed ++ [r]
    steps := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hg := miss_gap F δ hgap a.budget a.fed r hmiss
      have hs := a.steps
      change δ ≤ move at hg
      rw [hc]
      nlinarith
    cap := hcap }
  refine ⟨some b, (F.policy _).legal a.fed r, ?_, ?_⟩
  · change move ≤ a.total + move - a.total
    linarith
  · intro hist ha
    obtain ⟨hsub, hb, hbud, ht⟩ := invariant_mono F δ (List.sublist_append_left hist [r]) (some a) ha
    refine ⟨?_, hb, hbud, ?_⟩
    · exact ha.1.append (List.Sublist.refl [r])
    · change a.total + move ≤ 2 * C * (a.budget - a.base) + F.cost δ a.budget (a.fed ++ [r])
      rw [hc]
      linarith

end GeneralizedKServer.UpperBound.BudgetRemoval

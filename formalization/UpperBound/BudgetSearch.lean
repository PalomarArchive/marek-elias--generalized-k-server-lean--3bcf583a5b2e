module

public import UpperBound.BudgetFacts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite budget search and certificates for rejected responses

After returning to the original start, all rejected fresh attempts execute no
movement. The least successful doubling is found by a terminating natural search.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.BudgetRemoval
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable {s : Config X} {C δ : ℝ}

structure Family (s : Config X) (D : ℕ) (C : ℝ) where
  policy : ℕ → OnlineAlg s D
  bound : ∀ H hist, hist.length ≤ H → algCost (policy H) hist ≤ C * optCost s hist

def Family.cost (F : Family s D C) (δ b : ℝ) (fed : List (Request X D)) : ℝ :=
  algCost (F.policy (horizon C δ b)) fed

def Family.place (F : Family s D C) (δ b : ℝ) (fed : List (Request X D)) : Config X :=
  (F.policy (horizon C δ b)).pos fed

@[simp] theorem Family.place_nil (F : Family s D C) (δ b : ℝ) : F.place δ b [] = s := (F.policy _).initial
@[simp] theorem Family.cost_nil (F : Family s D C) (δ b : ℝ) : F.cost δ b [] = 0 := rfl

theorem Family.singleton_bound (F : Family s D C) (δ b : ℝ) (r : Request X D) :
    F.cost δ b [r] ≤ C * optCost s [r] := F.bound _ _ (by simpa using! horizon_pos C δ b)

theorem Family.abort (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (fed hist : List (Request X D))
    (hsub : fed.Sublist hist) (hn : fed.length ≤ horizon C δ b) (hbad : C * b < F.cost δ b fed) :
    b < optCost s hist := by
  have h := hbad.trans_le ((F.bound _ _ hn).trans
    (mul_le_mul_of_nonneg_left (optCost_sublist s hsub) hC.le))
  exact (mul_lt_mul_iff_right₀ hC).mp h

def doubled (b : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1) * b

@[simp] theorem doubled_zero (b : ℝ) : doubled b 0 = 2 * b := by simp [doubled]

theorem doubled_succ (b : ℝ) (n : ℕ) : doubled b (n + 1) = 2 * doubled b n := by
  unfold doubled
  rw [pow_succ]
  ring

theorem doubled_ge (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : 2 * b ≤ doubled b n := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hp hb
  unfold doubled
  rw [pow_succ]
  nlinarith

theorem fresh_exists (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b) (r : Request X D) :
    ∃ n, F.cost δ (doubled b n) [r] ≤ C * doubled b n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (optCost s [r] / b) (by norm_num : (1 : ℝ) < 2)
  have hg : optCost s [r] < (2 : ℝ) ^ n * b := (div_lt_iff₀ hb).mp hn
  have hbd : (2 : ℝ) ^ n * b ≤ doubled b n := by
    unfold doubled
    rw [pow_succ]
    have hp : 0 ≤ (2 : ℝ) ^ n * b := by positivity
    nlinarith
  exact ⟨n, (F.singleton_bound δ _ r).trans (mul_le_mul_of_nonneg_left (hg.le.trans hbd) hC.le)⟩

def restartBudget (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b) (r : Request X D) : ℝ :=
  doubled b (Nat.find (fresh_exists F hC δ b hb r))

theorem restartBudget_ge (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b) (r : Request X D) :
    2 * b ≤ restartBudget F hC δ b hb r := doubled_ge b hb.le _

theorem restartBudget_pos (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b) (r : Request X D) :
    0 < restartBudget F hC δ b hb r := (by positivity : (0 : ℝ) < 2 * b).trans_le (restartBudget_ge F hC δ b hb r)

theorem restartBudget_cap (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b) (r : Request X D) :
    F.cost δ (restartBudget F hC δ b hb r) [r] ≤ C * restartBudget F hC δ b hb r :=
  Nat.find_spec (fresh_exists F hC δ b hb r)

/-- Either the previous active budget was the last rejection, or the immediately
preceding fresh attempt rejected its sole pending request. -/
theorem restartBudget_certificate (F : Family s D C) (hC : 0 < C) (δ b : ℝ) (hb : 0 < b)
    (r : Request X D) {B : ℝ} (hbB : b < B) (hrB : optCost s [r] ≤ B) :
    restartBudget F hC δ b hb r ≤ 2 * B := by
  generalize hn : Nat.find (fresh_exists F hC δ b hb r) = n
  cases n with
  | zero => simpa only [restartBudget, hn, doubled_zero] using! (mul_le_mul_of_nonneg_left hbB.le (by norm_num : (0 : ℝ) ≤ 2))
  | succ n =>
    have hbad := Nat.find_min (fresh_exists F hC δ b hb r) (m := n) (by omega)
    have hlt : doubled b n < optCost s [r] :=
      (mul_lt_mul_iff_right₀ hC).mp ((lt_of_not_ge hbad).trans_le (F.singleton_bound δ _ r))
    have he : restartBudget F hC δ b hb r = 2 * doubled b n := by rw [restartBudget, hn, doubled_succ]
    rw [he]
    exact mul_le_mul_of_nonneg_left (hlt.le.trans hrB) (by norm_num)

end GeneralizedKServer.UpperBound.BudgetRemoval

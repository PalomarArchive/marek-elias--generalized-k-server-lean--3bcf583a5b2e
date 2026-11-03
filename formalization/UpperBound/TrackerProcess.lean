module

public import UpperBound.TrackerLoop

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One causal posterior tracker for every finite prefix -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PosteriorTracker
open OrderedPotential TrackerWeights
universe u v w
variable {X : Type u} [MetricSpace X] [Fintype X]

def pools {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X) : ℕ → Fin (M θ) → X
  | 0 => fun _ => x₀
  | n + 1 => update hθ (μ (n + 1)) (pools hθ x₀ μ n)

def stepCost {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X) (n : ℕ) : ℝ :=
  updateCost hθ (μ (n + 1)) (pools hθ x₀ μ n)

@[simp] theorem pools_zero {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X) :
    pools hθ x₀ μ 0 = fun _ => x₀ := rfl

theorem pools_succ {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X) (n : ℕ) :
    pools hθ x₀ μ (n + 1) = update hθ (μ (n + 1)) (pools hθ x₀ μ n) := rfl

theorem pools_covers {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X) (n : ℕ) :
    Covers θ (μ (n + 1)) (pools hθ x₀ μ (n + 1)) := update_covers hθ _ _

theorem pools_initial_covers {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ : ℕ → FiniteLaw X)
    (h₀ : μ 0 = FiniteLaw.pure x₀) : Covers θ (μ 0) (pools hθ x₀ μ 0) := by
  intro r hr
  by_cases h : r = x₀
  · subst r; exact ⟨⟨0, M_pos θ⟩, rfl⟩
  · rw [h₀] at hr
    simp [FiniteLaw.pure_apply, h] at hr
    linarith

theorem pools_causal {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ ν : ℕ → FiniteLaw X)
    (n : ℕ) (h : ∀ t, t ≤ n → μ t = ν t) : pools hθ x₀ μ n = pools hθ x₀ ν n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pools_succ, pools_succ, h _ le_rfl, ih (fun t ht => h t (by omega))]

theorem stepCost_causal {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ ν : ℕ → FiniteLaw X)
    (n : ℕ) (h : ∀ t, t ≤ n + 1 → μ t = ν t) : stepCost hθ x₀ μ n = stepCost hθ x₀ ν n := by
  unfold stepCost
  rw [h _ le_rfl, pools_causal hθ x₀ μ ν n (fun t ht => h t (by omega))]

theorem replacement_trace_causal {θ : ℝ} (hθ : 0 < θ) (x₀ : X) (μ ν : ℕ → FiniteLaw X)
    (n : ℕ) (h : ∀ t, t ≤ n + 1 → μ t = ν t) :
    repair hθ (μ (n + 1)) (pools hθ x₀ μ n) = repair hθ (ν (n + 1)) (pools hθ x₀ ν n) := by
  rw [h _ le_rfl, pools_causal hθ x₀ μ ν n (fun t ht => h t (by omega))]

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

omit [Fintype O] in
theorem pools_adapted {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (n : ℕ) :
    ∃ a : O → Fin (M θ) → X, ∀ ω, pools hθ x₀ (Features.posteriors P obs Y ω) n = a (obs n ω) := by
  induction n with
  | zero => exact ⟨fun _ _ => x₀, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨forget, hf⟩ := href n
    refine ⟨fun o => update hθ (P.conditionalLaw (obs (n + 1)) o (Y (n + 1))) (a (forget o)), ?_⟩
    intro ω
    rw [pools_succ, ha, hf]
    rfl

omit [MetricSpace X] in
theorem observed_expect (P : FiniteLaw Ω) (obs : Ω → O) (Y : Ω → X) (f : O → X → ℝ) :
    P.expect (fun ω => (P.conditionalLaw obs (obs ω) Y).expect (f (obs ω))) =
      P.expect (fun ω => f (obs ω) (Y ω)) := by
  rw [← P.expect_map obs (fun o => (P.conditionalLaw obs o Y).expect (f o))]
  simp only [FiniteLaw.conditionalLaw_expect]
  change (∑ o, P.map obs o * (P.fiber obs o).expect (fun ω => f o (Y ω))) = _
  simp_rw [P.weighted_fiber_expect]
  rw [Finset.sum_comm]
  unfold FiniteLaw.expect
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (obs ω)]
  · simp
  · intro o _ ho; simp [Ne.symm ho]
  · simp

theorem observed_update_bound {θ : ℝ} (hθ : 0 < θ)
    (P : FiniteLaw Ω) (obs : Ω → O) (Y : Ω → X) (a : O → Fin (M θ) → X) :
    gamma θ * P.expect (fun ω => updateCost hθ (P.conditionalLaw obs (obs ω) Y) (a (obs ω))) +
      P.expect (fun ω => potential (update hθ (P.conditionalLaw obs (obs ω) Y) (a (obs ω))) (Y ω)) ≤
      P.expect (fun ω => potential (a (obs ω)) (Y ω)) := by
  have h := P.expect_mono (fun ω => update_bound hθ (P.conditionalLaw obs (obs ω) Y) (a (obs ω)))
  rw [FiniteLaw.expect_add, FiniteLaw.expect_mul,
    observed_expect P obs Y (fun o => potential (update hθ (P.conditionalLaw obs o Y) (a o))),
    observed_expect P obs Y (fun o => potential (a o))] at h
  exact h

theorem prefix_potential {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    gamma θ * (∑ t ∈ Finset.range N, P.expect (fun ω => stepCost hθ x₀ (Features.posteriors P obs Y ω) t)) +
      P.expect (fun ω => potential (pools hθ x₀ (Features.posteriors P obs Y ω) N) (Y N ω)) ≤
      TrackerWeights.A (M θ) * ∑ t ∈ Finset.range N, P.expect (fun ω => dist (Y t ω) (Y (t + 1) ω)) := by
  induction N with
  | zero => simp [h₀, potential_initial]
  | succ n ih =>
    obtain ⟨a, ha⟩ := pools_adapted hθ x₀ P obs Y href n
    obtain ⟨forget, hf⟩ := href n
    let Q : O → Fin (M θ) → X := fun o => a (forget o)
    have hQ (ω : Ω) : pools hθ x₀ (Features.posteriors P obs Y ω) n = Q (obs (n + 1) ω) := by
      rw [ha, hf]; rfl
    have hd := observed_update_bound hθ P (obs (n + 1)) (Y (n + 1)) Q
    have hp : P.expect (fun ω => potential (Q (obs (n + 1) ω)) (Y (n + 1) ω)) ≤
        P.expect (fun ω => potential (pools hθ x₀ (Features.posteriors P obs Y ω) n) (Y n ω)) +
        TrackerWeights.A (M θ) * P.expect (fun ω => dist (Y n ω) (Y (n + 1) ω)) := by
      rw [← FiniteLaw.expect_mul, ← FiniteLaw.expect_add]
      apply P.expect_mono
      intro ω
      rw [← hQ]
      have h := (abs_le.mp (potential_lipschitz (pools hθ x₀ (Features.posteriors P obs Y ω) n)
        (Y (n + 1) ω) (Y n ω))).2
      rw [dist_comm (Y (n + 1) ω)] at h
      linarith
    have he (ω : Ω) : update hθ (P.conditionalLaw (obs (n + 1)) (obs (n + 1) ω) (Y (n + 1))) (Q (obs (n + 1) ω)) =
        pools hθ x₀ (Features.posteriors P obs Y ω) (n + 1) := by rw [pools_succ, hQ]; rfl
    have hec (ω : Ω) : updateCost hθ (P.conditionalLaw (obs (n + 1)) (obs (n + 1) ω) (Y (n + 1))) (Q (obs (n + 1) ω)) =
        stepCost hθ x₀ (Features.posteriors P obs Y ω) n := by rw [stepCost, hQ]; rfl
    simp only [he, hec] at hd
    simp only [Finset.sum_range_succ]
    linarith

theorem prefix_cost {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N, stepCost hθ x₀ (Features.posteriors P obs Y ω) t) ≤
      B θ * P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω) (Y (t + 1) ω)) := by
  have h := prefix_potential hθ x₀ P obs Y href h₀ N
  have hn := P.expect_nonneg (fun ω => potential_nonneg (pools hθ x₀ (Features.posteriors P obs Y ω) N) (Y N ω))
  rw [FiniteLaw.expect_sum_finset, FiniteLaw.expect_sum_finset]
  apply (mul_le_mul_iff_right₀ (gamma_pos hθ)).mp
  rw [← mul_assoc, gamma_mul_B hθ]
  linarith

theorem prefix_zero_cost {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ)
    (hz : P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω) (Y (t + 1) ω)) = 0) :
    P.expect (fun ω => ∑ t ∈ Finset.range N, stepCost hθ x₀ (Features.posteriors P obs Y ω) t) = 0 := by
  apply le_antisymm
  · simpa [hz] using! prefix_cost hθ x₀ P obs Y href h₀ N
  · exact P.expect_nonneg (fun ω => Finset.sum_nonneg (fun _ _ => traceCost_nonneg _ _))

theorem prefix_cost_lt {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ)
    (hp : 0 < P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω) (Y (t + 1) ω))) :
    P.expect (fun ω => ∑ t ∈ Finset.range N, stepCost hθ x₀ (Features.posteriors P obs Y ω) t) <
      (M θ : ℝ) * P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω) (Y (t + 1) ω)) :=
  (prefix_cost hθ x₀ P obs Y href h₀ N).trans_lt (mul_lt_mul_of_pos_right (B_lt_M hθ) hp)

end GeneralizedKServer.UpperBound.PosteriorTracker

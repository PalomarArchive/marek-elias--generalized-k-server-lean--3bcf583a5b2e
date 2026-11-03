module

public import UpperBound.FiniteFeatures

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One reference process for deterministic laws and hidden-state posteriors -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v w z
variable {A : Type u} [Fintype A] {I : Type v} [Fintype I]

namespace FiniteLaw

theorem expect_sum_finset {J : Type*} (μ : FiniteLaw A) (s : Finset J) (g : J → A → ℝ) :
    μ.expect (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, μ.expect (g j) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

end FiniteLaw

namespace Features

def states (f : I → A → ℝ) (m : ℕ) (q₀ : I → Reference.Grid m) (μ : ℕ → FiniteLaw A) :
    ℕ → I → Reference.Grid m :=
  fun n i => Reference.run m (q₀ i) (fun t => (μ t).expect (f i)) n

omit [Fintype I] in
@[simp] theorem states_zero (f : I → A → ℝ) (m : ℕ) (q₀ : I → Reference.Grid m) (μ : ℕ → FiniteLaw A) :
    states f m q₀ μ 0 = q₀ := rfl

omit [Fintype I] in
theorem states_succ (f : I → A → ℝ) (m : ℕ) (q₀ : I → Reference.Grid m) (μ : ℕ → FiniteLaw A) (n : ℕ) :
    states f m q₀ μ (n + 1) = update f (μ (n + 1)) (states f m q₀ μ n) := rfl

omit [Fintype I] in
theorem states_compatible (f : I → A → ℝ) (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1)
    {m : ℕ} (hm : 0 < m) (q₀ : I → Reference.Grid m) (μ : ℕ → FiniteLaw A)
    (h₀ : ∀ i, (μ 0).expect (f i) = Reference.value (q₀ i)) (n : ℕ) (i : I) :
    |(μ n).expect (f i) - Reference.value (states f m q₀ μ n i)| ≤ Reference.eta m := by
  cases n with
  | zero => simpa only [states_zero, h₀, sub_self, abs_zero] using! (Reference.eta_pos hm).le
  | succ n =>
    obtain ⟨hp, hp1⟩ := (μ (n + 1)).expect_Icc (hf₀ i) (hf₁ i)
    exact Reference.update_close hm hp hp1 _

theorem changes_variation (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1)
    {m : ℕ} (hm : 0 < m) (q₀ : I → Reference.Grid m) (μ : ℕ → FiniteLaw A)
    (h₀ : ∀ i, (μ 0).expect (f i) = Reference.value (q₀ i)) (N : ℕ) :
    (∑ t ∈ Finset.range N, changes c f (μ (t + 1)) (states f m q₀ μ t)) ≤
      2 * m * ∑ t ∈ Finset.range N, variation c f (μ (t + 1)) (μ t) := by
  unfold changes variation
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, c i * (2 * m * ∑ t ∈ Finset.range N, |(μ (t + 1)).expect (f i) - (μ t).expect (f i)|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Reference.count_variation hm (q₀ i) (fun t => (μ t).expect (f i))
          (fun t => ((μ t).expect_Icc (hf₀ i) (hf₁ i)).1)
          (fun t => ((μ t).expect_Icc (hf₀ i) (hf₁ i)).2) (h₀ i) N) (hc i)
    _ = _ := by
      simp only [Finset.mul_sum, mul_left_comm]
      rw [Finset.sum_comm]

variable {Ω : Type w} [Fintype Ω] {O : Type z} [Fintype O]

theorem observed_update_drop (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1)
    {m : ℕ} (hm : 0 < m) (μ : FiniteLaw Ω) (obs : Ω → O) (X : Ω → A)
    (q : O → I → Reference.Grid m) :
    (3 / 4 : ℝ) * Reference.eta m ^ 2 *
      μ.expect (fun ω => changes c f (μ.conditionalLaw obs (obs ω) X) (q (obs ω))) +
      μ.expect (fun ω => potential c f (X ω) (update f (μ.conditionalLaw obs (obs ω) X) (q (obs ω)))) ≤
    μ.expect (fun ω => potential c f (X ω) (q (obs ω))) := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (μ.observed_reference_drop obs (fun ω => f i (X ω))
      (fun ω => hf₀ i (X ω)) (fun ω => hf₁ i (X ω)) hm (fun o => q o i)) (hc i))
  simpa only [changes, potential, update, FiniteLaw.expect_sum, FiniteLaw.expect_mul,
    FiniteLaw.conditionalLaw_expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm] using hs

def posteriors (μ : FiniteLaw Ω) (obs : ℕ → Ω → O) (X : ℕ → Ω → A) (ω : Ω) (n : ℕ) : FiniteLaw A :=
  μ.conditionalLaw (obs n) (obs n ω) (X n)

omit [Fintype O] [Fintype I] in
theorem states_adapted (f : I → A → ℝ) (m : ℕ) (q₀ : I → Reference.Grid m)
    (μ : FiniteLaw Ω) (obs : ℕ → Ω → O) (X : ℕ → Ω → A)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (n : ℕ) :
    ∃ q : O → I → Reference.Grid m, ∀ ω, states f m q₀ (posteriors μ obs X ω) n = q (obs n ω) := by
  induction n with
  | zero => exact ⟨fun _ => q₀, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨forget, hforget⟩ := href n
    refine ⟨fun o => update f (μ.conditionalLaw (obs (n + 1)) o (X (n + 1))) (q (forget o)), ?_⟩
    intro ω
    rw [states_succ, hq, hforget]
    rfl

/-- The hidden-state squared-error potential telescopes from zero. The old
reference is observable, but the hidden variables themselves need not be. -/
theorem posterior_change_potential (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1)
    (d : A → A → ℝ) (C : ℝ)
    (hmove : ∀ x y, (∑ i, c i * |f i x - f i y|) ≤ C * d x y)
    {m : ℕ} (hm : 0 < m) (q₀ : I → Reference.Grid m)
    (μ : FiniteLaw Ω) (obs : ℕ → Ω → O) (X : ℕ → Ω → A)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω i, f i (X 0 ω) = Reference.value (q₀ i)) (N : ℕ) :
    (3 / 4 : ℝ) * Reference.eta m ^ 2 *
        (∑ t ∈ Finset.range N, μ.expect (fun ω => changes c f
          (posteriors μ obs X ω (t + 1)) (states f m q₀ (posteriors μ obs X ω) t))) +
      μ.expect (fun ω => potential c f (X N ω) (states f m q₀ (posteriors μ obs X ω) N)) ≤
      2 * C * ∑ t ∈ Finset.range N, μ.expect (fun ω => d (X t ω) (X (t + 1) ω)) := by
  induction N with
  | zero => simp [potential_initial c f _ _ (h₀ _)]
  | succ n ih =>
    obtain ⟨q, hq⟩ := states_adapted f m q₀ μ obs X href n
    obtain ⟨forget, hforget⟩ := href n
    let Q : O → I → Reference.Grid m := fun o => q (forget o)
    have hQ (ω : Ω) : states f m q₀ (posteriors μ obs X ω) n = Q (obs (n + 1) ω) := by
      rw [hq, hforget]
      rfl
    have hd := observed_update_drop c hc f hf₀ hf₁ hm μ (obs (n + 1)) (X (n + 1)) Q
    have hp : μ.expect (fun ω => potential c f (X (n + 1) ω) (Q (obs (n + 1) ω))) ≤
        μ.expect (fun ω => potential c f (X n ω) (states f m q₀ (posteriors μ obs X ω) n)) +
        2 * C * μ.expect (fun ω => d (X n ω) (X (n + 1) ω)) := by
      rw [← FiniteLaw.expect_mul, ← FiniteLaw.expect_add]
      apply μ.expect_mono
      intro ω
      rw [← hQ]
      have hv := potential_movement c hc f hf₀ hf₁ hm (X n ω) (X (n + 1) ω)
        (states f m q₀ (posteriors μ obs X ω) n)
      have hf : (∑ i, c i * |f i (X (n + 1) ω) - f i (X n ω)|) ≤ C * d (X n ω) (X (n + 1) ω) := by
        simpa only [abs_sub_comm] using! hmove (X n ω) (X (n + 1) ω)
      linarith
    simp only [Finset.sum_range_succ, states_succ]
    have he (ω : Ω) : update f (μ.conditionalLaw (obs (n + 1)) (obs (n + 1) ω) (X (n + 1))) (Q (obs (n + 1) ω)) =
        update f (posteriors μ obs X ω (n + 1)) (states f m q₀ (posteriors μ obs X ω) n) := by rw [hQ]; rfl
    simp only [he] at hd
    have hec (ω : Ω) : changes c f (μ.conditionalLaw (obs (n + 1)) (obs (n + 1) ω) (X (n + 1))) (Q (obs (n + 1) ω)) =
        changes c f (posteriors μ obs X ω (n + 1)) (states f m q₀ (posteriors μ obs X ω) n) := by rw [hQ]; rfl
    simp only [hec] at hd
    linarith

end Features
end GeneralizedKServer.UpperBound

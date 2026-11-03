module

public import UpperBound.FixedSelector
public import UpperBound.JointLaw

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Both movement bounds for the same fixed selector and reference rule -/

noncomputable section
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.Moments
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]
variable {S : DyadicScales X} {m : ℕ} {ε : ℝ}

theorem update_compatible (hm : 0 < m) (μ : FiniteLaw (Config X)) (q : Profile S m) :
    Compatible S μ (Features.update (feature S) μ q) := by
  intro a
  obtain ⟨h0, h1⟩ := moment_Icc S μ a
  exact Reference.update_close hm h0 h1 (q a)

theorem distance_update_le (μ : FiniteLaw (Config X)) (q : Profile S m) :
    distance S q (Features.update (feature S) μ q) ≤ Features.changes (weight S) (feature S) μ q := by
  apply (WeightedProfiles.le_changed_sum (nnWeight S) q (Features.update (feature S) μ q)).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Reference.update (μ.expect (feature S a)) (q a) = q a
  · simp [Features.update, Reference.changed, h]
  · simp [Features.update, Reference.changed, h, Ne.symm h, nnWeight]; rfl

theorem selector_step (A : SelectorMap S m D ε) (μ : FiniteLaw (Config X)) (q : Profile S m) :
    d1 (A q) (A (Features.update (feature S) μ q)) ≤
      2 * k * Features.changes (weight S) (feature S) μ q := by
  calc
    _ ≤ ∑ _i : Fin k, 2 * distance S q (Features.update (feature S) μ q) :=
      Finset.sum_le_sum (fun i _ => A.lipschitz q _ i)
    _ = 2 * k * distance S q (Features.update (feature S) μ q) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (distance_update_le μ q) (by positivity)

def position (A : SelectorMap S m D ε) (x₀ : Config X) (μ : ℕ → FiniteLaw (Config X)) (n : ℕ) : Config X :=
  A (Features.states (feature S) m (diracProfile S m x₀) μ n)

@[simp] theorem position_zero (A : SelectorMap S m D ε) (x₀ : Config X) (μ : ℕ → FiniteLaw (Config X)) :
    position A x₀ μ 0 = x₀ := A.dirac x₀

theorem position_service (A : FixedSelector S m D ε) (hm : 0 < m) (x₀ : Config X)
    (μ : ℕ → FiniteLaw (Config X)) (n : ℕ) (R : Cross X) (hwidth : R.card ≤ D)
    (hs : 1 - ε ≤ (μ (n + 1)).mass (fun x => Serves x R)) :
    Serves (position A.toSelectorMap x₀ μ (n + 1)) R :=
  A.service _ R ⟨hwidth, μ (n + 1), update_compatible hm _ _, hs⟩

/-- Deterministic full-joint-law conversion, with no initial or additive cost. -/
theorem deterministic_movement (A : SelectorMap S m D ε) (hm : 0 < m) (x₀ : Config X)
    (μ : ℕ → FiniteLaw (Config X)) (h₀ : μ 0 = FiniteLaw.pure x₀) (N : ℕ) :
    (∑ t ∈ Finset.range N, d1 (position A x₀ μ t) (position A x₀ μ (t + 1))) ≤
      (2 : ℝ) ^ (k + 3) * k * m * ∑ t ∈ Finset.range N, W1 d1 (μ t) (μ (t + 1)) := by
  have hi (a : Index S) : (μ 0).expect (feature S a) = Reference.value (diracProfile S m x₀ a) := by
    rw [h₀, FiniteLaw.expect_pure, diracProfile_value S hm]
  have hc := Features.changes_variation (weight S) (fun a => (weight_pos S a).le) (feature S)
    (feature_nonneg S) (feature_le_one S) hm (diracProfile S m x₀) μ hi N
  have ht : (∑ t ∈ Finset.range N, Features.variation (weight S) (feature S) (μ (t + 1)) (μ t)) ≤
      (2 : ℝ) ^ (k + 1) * ∑ t ∈ Finset.range N, W1 d1 (μ t) (μ (t + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have h := moment_transport S (μ (t + 1)) (μ t)
    rw [W1_symm d1 d1_comm (μ (t + 1)) (μ t)] at h
    exact h
  have hs : (∑ t ∈ Finset.range N, d1 (position A x₀ μ t) (position A x₀ μ (t + 1))) ≤
      2 * k * ∑ t ∈ Finset.range N, Features.changes (weight S) (feature S) (μ (t + 1))
        (Features.states (feature S) m (diracProfile S m x₀) μ t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => selector_step A (μ (t + 1)) _)
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * k)
  have h2 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * k * (2 * m))
  have he : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by
    rw [show k + 3 = k + 1 + 2 by omega, pow_add]; ring
  rw [he]
  nlinarith

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

/-- Bayesian conversion uses the same position function. Hidden states are not
required to be observed; only the observation maps refine with time. -/
theorem bayesian_movement (A : SelectorMap S m D ε) (hm : 0 < m) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => ∑ t ∈ Finset.range N,
      d1 (position A x₀ (Features.posteriors P obs Y ω) t)
        (position A x₀ (Features.posteriors P obs Y ω) (t + 1))) ≤
      (64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2 *
        P.expect (fun ω => ∑ t ∈ Finset.range N, d1 (Y t ω) (Y (t + 1) ω)) := by
  let q₀ := diracProfile S m x₀
  let C := ∑ t ∈ Finset.range N, P.expect (fun ω => Features.changes (weight S) (feature S)
    (Features.posteriors P obs Y ω (t + 1))
    (Features.states (feature S) m q₀ (Features.posteriors P obs Y ω) t))
  let H := ∑ t ∈ Finset.range N, P.expect (fun ω => d1 (Y t ω) (Y (t + 1) ω))
  have hp := Features.posterior_change_potential (weight S) (fun a => (weight_pos S a).le) (feature S)
    (feature_nonneg S) (feature_le_one S) d1 ((2 : ℝ) ^ (k + 1)) (feature_movement S) hm q₀ P obs Y href
    (fun ω a => by rw [h₀ ω]; exact (diracProfile_value S hm x₀ a).symm) N
  have hp0 : 0 ≤ P.expect (fun ω => Features.potential (weight S) (feature S) (Y N ω)
      (Features.states (feature S) m q₀ (Features.posteriors P obs Y ω) N)) :=
    P.expect_nonneg (fun ω => Features.potential_nonneg _ (fun a => (weight_pos S a).le) _ _ _)
  have hc : (3 / 4 : ℝ) * Reference.eta m ^ 2 * C ≤ 2 * (2 : ℝ) ^ (k + 1) * H := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc' := mul_le_mul_of_nonneg_left hc (sq_nonneg (m : ℝ))
  have heta : (m : ℝ) ^ 2 * Reference.eta m ^ 2 = 1 := by
    unfold Reference.eta
    field_simp
  have hcount : C ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * H := by
    have he : (m : ℝ) ^ 2 * ((3 / 4 : ℝ) * Reference.eta m ^ 2 * C) = (3 / 4 : ℝ) * C := by
      calc _ = (3 / 4 : ℝ) * ((m : ℝ) ^ 2 * Reference.eta m ^ 2) * C := by ring
           _ = _ := by rw [heta]; ring
    rw [he] at hc'
    nlinarith
  have hs : P.expect (fun ω => ∑ t ∈ Finset.range N,
      d1 (position A x₀ (Features.posteriors P obs Y ω) t)
        (position A x₀ (Features.posteriors P obs Y ω) (t + 1))) ≤ 2 * k * C := by
    rw [FiniteLaw.expect_sum_finset, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← FiniteLaw.expect_mul]
    exact P.expect_mono (fun ω => selector_step A _ _)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun t _ => P.expect_nonneg (fun ω => d1_nonneg _ _))
  have hc'' := mul_le_mul_of_nonneg_left hcount (by positivity : (0 : ℝ) ≤ 2 * k)
  simp only [FiniteLaw.expect_sum_finset] at hs ⊢
  change _ ≤ (64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2 * H
  have hnn : 0 ≤ (k : ℝ) * (2 : ℝ) ^ k * (m : ℝ) ^ 2 * H :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by norm_num) k)) (sq_nonneg _)) hH
  rw [pow_succ] at hc''
  nlinarith only [hs, hc'', hnn]

end GeneralizedKServer.UpperBound.Moments

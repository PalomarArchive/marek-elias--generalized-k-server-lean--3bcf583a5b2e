module

public import UpperBound.AuxiliaryConversion

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The two physical conversion factors, with zero initial and additive cost -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.MovingConverter
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ} {S : DyadicScales (Targets X θ)} {m : ℕ} {ε : ℝ}
variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

theorem expected_physical_bound (F : Moments.SelectorMap S m D ε) (hθ : 0 < θ) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    (haux : P.expect (fun ω => TransferGeometry.movement
      (Moments.position F zero (auxLaw hθ x₀ (Features.posteriors P obs Y ω))) N) ≤
      C * (sampleLaw hθ x₀ P obs Y href N).expect
        (fun s => TransferGeometry.movement (fun n => hiddenAux hθ x₀ P obs Y href N n s) N)) :
    P.expect (fun ω => TransferGeometry.movement (position F hθ x₀ (Features.posteriors P obs Y ω)) N) ≤
      400 * (TrackerWeights.M θ : ℝ) ^ 3 * C * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have hL := P.expect_nonneg (fun ω => TransferGeometry.movement_nonneg (fun t => Y t ω) N)
  have hV := P.expect_nonneg (fun ω => TransferGeometry.poolCost_nonneg (pools hθ x₀ (Features.posteriors P obs Y ω)) N)
  have htrack := (expected_poolCost hθ x₀ P obs Y href h₀ N).trans
    (mul_le_mul_of_nonneg_right (TrackerWeights.B_lt_M hθ).le hL)
  have hdecode := P.expect_mono (fun ω => TransferGeometry.decode_movement
    (pools hθ x₀ (Features.posteriors P obs Y ω)) (pools_initial hθ x₀ _)
    (Moments.position F zero (auxLaw hθ x₀ (Features.posteriors P obs Y ω))) N)
  simp only [FiniteLaw.expect_add, FiniteLaw.expect_mul] at hdecode
  have hcast : ((TrackerWeights.M θ - 1 : ℕ) : ℝ) = (TrackerWeights.M θ : ℝ) - 1 := by
    rw [Nat.cast_sub (TrackerWeights.M_pos θ), Nat.cast_one]
  rw [hcast] at hdecode
  have hmul := mul_le_mul_of_nonneg_left haux (show (0 : ℝ) ≤ (TrackerWeights.M θ : ℝ) - 1 by
    have : (1 : ℝ) ≤ TrackerWeights.M θ := by exact_mod_cast TrackerWeights.M_pos θ
    linarith)
  apply TransferConstants.physical_bound (by exact_mod_cast TrackerWeights.M_pos θ) hL hV hC htrack
    (hiddenAux_movement hθ x₀ P obs Y href N)
  change P.expect (fun ω => TransferGeometry.movement
    (position F hθ x₀ (Features.posteriors P obs Y ω)) N) ≤ _ at hdecode
  linarith

theorem bayesian_movement (F : Moments.SelectorMap S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hC : 1 ≤ (64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => TransferGeometry.movement (position F hθ x₀ (Features.posteriors P obs Y ω)) N) ≤
      400 * (TrackerWeights.M θ : ℝ) ^ 3 * ((64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2) *
        P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) :=
  expected_physical_bound F hθ x₀ P obs Y href h₀ N hC (bayesian_auxiliary F hm hθ x₀ P obs Y href N)

omit [Fintype O] in
theorem deterministic_movement (F : Moments.SelectorMap S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hC : 1 ≤ (2 : ℝ) ^ (k + 3) * k * m) (x₀ : Config X)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    TransferGeometry.movement (position F hθ x₀ (fun t => P.map (Y t))) N ≤
      400 * (TrackerWeights.M θ : ℝ) ^ 3 * ((2 : ℝ) ^ (k + 3) * k * m) *
        P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have hpost (ω : Ω) : Features.posteriors P (fun _ _ => ()) Y ω = fun t => P.map (Y t) := by
    funext t
    exact FiniteLaw.conditionalLaw_const _ _ _
  have hh := expected_physical_bound F hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) h₀ N hC (by
    simp only [hpost, FiniteLaw.expect_const]
    exact deterministic_auxiliary F hm hθ x₀ P Y N)
  simpa only [hpost, FiniteLaw.expect_const] using! hh

end GeneralizedKServer.UpperBound.MovingConverter

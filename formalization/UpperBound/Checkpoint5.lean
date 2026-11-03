module

public import UpperBound.TrackerProcess
public import UpperBound.Checkpoint4

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Checkpoint 5: the constructed exponential-size posterior tracker

Every replacement is charged, including several replacements during one law
update. The rule consumes only the previous pool and current posterior. Its
bound starts from zero potential and holds for every prefix of the same rule.
No envelope, paying-replacement, or termination contract is assumed.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v w
variable {X : Type u} [MetricSpace X] [Fintype X]

theorem posterior_tracker_service {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    (μ : ℕ → FiniteLaw X) (n : ℕ) (r : X) (hr : θ ≤ μ (n + 1) r) :
    ∃ i, PosteriorTracker.pools hθ x₀ μ (n + 1) i = r :=
  PosteriorTracker.pools_covers hθ x₀ μ n r hr

/-- Theorem 6.3, with the actual full replacement trace visible in the cost. -/
theorem posterior_tracker_cost {θ : ℝ} (hθ : 0 < θ) (x₀ : X)
    {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    TrackerWeights.B θ < TrackerWeights.M θ ∧
    P.expect (fun ω => ∑ t ∈ Finset.range N,
      PosteriorTracker.traceCost (PosteriorTracker.pools hθ x₀ (Features.posteriors P obs Y ω) t)
        (PosteriorTracker.repair hθ (Features.posteriors P obs Y ω (t + 1))
          (PosteriorTracker.pools hθ x₀ (Features.posteriors P obs Y ω) t))) ≤
      TrackerWeights.B θ * P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω) (Y (t + 1) ω)) :=
  ⟨TrackerWeights.B_lt_M hθ, PosteriorTracker.prefix_cost hθ x₀ P obs Y href h₀ N⟩

namespace TrackerWeights

def baselineTheta (k D : ℕ) : ℝ := 1 / (4 * Constants.F k D * D)

theorem baselineTheta_pos (k : ℕ) {D : ℕ} (hD : 0 < D) : 0 < baselineTheta k D := by
  have hF : (0 : ℝ) < Constants.F k D := by exact_mod_cast Constants.F_pos k D
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  unfold baselineTheta
  positivity

theorem baseline_pool_size (k : ℕ) {D : ℕ} (hD : 0 < D) :
    M (baselineTheta k D) = Constants.M k D := by
  have hF : (Constants.F k D : ℝ) ≠ 0 := by exact_mod_cast (Constants.F_pos k D).ne'
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : 6 / baselineTheta k D = (24 * Constants.F k D * D : ℕ) := by
    unfold baselineTheta
    push_cast
    field_simp
    ring
  simp only [M, q, he, Nat.ceil_natCast, Constants.M]

end TrackerWeights
end GeneralizedKServer.UpperBound

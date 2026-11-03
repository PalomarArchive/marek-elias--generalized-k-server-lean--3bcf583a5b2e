module

public import UpperBound.MovingConverter

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The constructed tracker as an observable moving pool -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.MovingConverter
open MovingPools
universe u v w
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ} {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

omit [∀ i, MetricSpace (X i)] in
theorem marginal_posterior (P : FiniteLaw Ω) (obs : Ω → O) (Y : Ω → Config X) (o : O) (i : Fin k) :
    (P.conditionalLaw obs o Y).map (fun x => x i) = P.conditionalLaw obs o (fun ω => Y ω i) :=
  (FiniteLaw.conditionalLaw_map P obs o Y (fun x => x i)).symm

theorem posterior_pools (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (ω : Ω) (n : ℕ) (i : Fin k) :
    pools hθ x₀ (Features.posteriors P obs Y ω) n i =
      PosteriorTracker.pools hθ (x₀ i) (Features.posteriors P obs (fun t ω => Y t ω i) ω) n := by
  apply PosteriorTracker.pools_causal
  intro t _
  exact marginal_posterior P (obs t) (Y t) (obs t ω) i

def observedPools (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) :
    ℕ → O → Pool X (TrackerWeights.M θ)
  | 0 => fun _ i _ => x₀ i
  | n + 1 => fun o i => (PosteriorTracker.pools_adapted hθ (x₀ i) P obs (fun t ω => Y t ω i) href (n + 1)).choose o

theorem observedPools_spec (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (n : ℕ) (ω : Ω) :
    observedPools hθ x₀ P obs Y href n (obs n ω) = pools hθ x₀ (Features.posteriors P obs Y ω) n := by
  funext i
  cases n with
  | zero => rfl
  | succ n =>
    rw [posterior_pools]
    exact ((PosteriorTracker.pools_adapted hθ (x₀ i) P obs (fun t ω => Y t ω i) href (n + 1)).choose_spec ω).symm

theorem observedEncoding_spec (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (n : ℕ) (ω : Ω) :
    CodedProcess.encoding obs href (observedPools hθ x₀ P obs Y href) n (obs n ω) =
      fun i => QuantizedPools.encode (fun t => pools hθ x₀ (Features.posteriors P obs Y ω) t i) n := by
  funext i x
  rw [CodedProcess.encoding, ObservedCode.encode_spec]
  have he : (fun t => observedPools hθ x₀ P obs Y href t (obs t ω) i) =
      fun t => pools hθ x₀ (Features.posteriors P obs Y ω) t i := by
    funext t
    rw [observedPools_spec]
  rw [he]

theorem observed_auxLaw (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (n : ℕ) (ω : Ω) :
    codedLaw (observedPools hθ x₀ P obs Y href n (obs n ω))
      (CodedProcess.encoding obs href (observedPools hθ x₀ P obs Y href) n (obs n ω))
      (P.conditionalLaw (obs n) (obs n ω) (Y n)) = auxLaw hθ x₀ (Features.posteriors P obs Y ω) n := by
  rw [observedPools_spec, observedEncoding_spec]
  rfl

theorem expected_poolCost (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (h₀ : ∀ ω, Y 0 ω = x₀) (N : ℕ) :
    P.expect (fun ω => TransferGeometry.poolCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N) ≤
      TrackerWeights.B θ * P.expect (fun ω => TransferGeometry.movement (fun t => Y t ω) N) := by
  have hpoint (ω : Ω) : TransferGeometry.poolCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N ≤
      ∑ i, ∑ t ∈ Finset.range N, PosteriorTracker.stepCost hθ (x₀ i)
        (Features.posteriors P obs (fun t ω => Y t ω i) ω) t := by
    unfold TransferGeometry.poolCost
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro t _
    simp only [posterior_pools]
    exact PosteriorTracker.finalPool_movement _ _
  calc
    _ ≤ P.expect (fun ω => ∑ i, ∑ t ∈ Finset.range N, PosteriorTracker.stepCost hθ (x₀ i)
        (Features.posteriors P obs (fun t ω => Y t ω i) ω) t) := P.expect_mono hpoint
    _ = ∑ i, P.expect (fun ω => ∑ t ∈ Finset.range N, PosteriorTracker.stepCost hθ (x₀ i)
        (Features.posteriors P obs (fun t ω => Y t ω i) ω) t) := FiniteLaw.expect_sum _ _
    _ ≤ ∑ i, TrackerWeights.B θ * P.expect (fun ω => ∑ t ∈ Finset.range N, dist (Y t ω i) (Y (t + 1) ω i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact PosteriorTracker.prefix_cost hθ (x₀ i) P obs (fun t ω => Y t ω i) href
        (fun ω => congrFun (h₀ ω) i) N
    _ = _ := by
      rw [← Finset.mul_sum, ← FiniteLaw.expect_sum]
      congr 2
      funext ω
      exact Finset.sum_comm

end GeneralizedKServer.UpperBound.MovingConverter

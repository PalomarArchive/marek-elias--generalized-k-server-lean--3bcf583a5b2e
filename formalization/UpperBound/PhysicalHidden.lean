module

public import UpperBound.ObservedPools
public import UpperBound.FiniteTime

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The actual finite hidden comparison process for the physical converter -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem expect_congr_support {S : Type*} [Fintype S] (P : FiniteLaw S) (f g : S → ℝ)
    (h : ∀ s, P s ≠ 0 → f s = g s) : P.expect f = P.expect g :=
  le_antisymm (P.expect_mono_support f g (fun s hs => (h s hs).le))
    (P.expect_mono_support g f (fun s hs => (h s hs).ge))

end FiniteLaw
namespace MovingConverter
open MovingPools
universe u v w
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ} {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

def sampleLaw (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) :
    FiniteLaw (Ω × Paths X N) := CodedProcess.law P obs (observedPools hθ x₀ P obs Y href) Y N

def hiddenAux (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ)
    (n : ℕ) (s : Ω × Paths X N) : Config (Targets X θ) :=
  FiniteTime.extend (fun t => CodedProcess.state obs href (observedPools hθ x₀ P obs Y href) t s) n

omit [Fintype O] in
theorem hiddenAux_initial (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ)
    (s : Ω × Paths X N) : hiddenAux hθ x₀ P obs Y href N 0 s = zero := by
  simp only [hiddenAux, FiniteTime.extend, FiniteTime.clamp_zero, CodedProcess.start]
  rfl

omit [Fintype O] in
theorem sampleLaw_fst (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) (f : Ω → ℝ) :
    (sampleLaw hθ x₀ P obs Y href N).expect (fun s => f s.1) = P.expect f := CodedProcess.fst_expect _ _ _ _ _ _

omit [Fintype O] in
theorem sampleLaw_support (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ)
    (s : Ω × Paths X N) (hs : sampleLaw hθ x₀ P obs Y href N s ≠ 0) : P s.1 ≠ 0 :=
  (mul_ne_zero_iff.mp hs).1

theorem hiddenAux_posterior (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N n : ℕ) (hn : n ≤ N)
    (ω : Ω) (hω : P ω ≠ 0) :
    (sampleLaw hθ x₀ P obs Y href N).conditionalLaw (obs n ∘ Prod.fst) (obs n ω)
      (hiddenAux hθ x₀ P obs Y href N n) = auxLaw hθ x₀ (Features.posteriors P obs Y ω) n := by
  have hm := CodedProcess.posterior P obs href (observedPools hθ x₀ P obs Y href) Y N
    (FiniteTime.clamp N n) (obs n ω) (by
      rw [FiniteTime.clamp_val N n hn]
      exact FiniteLaw.map_ne_zero P (obs n) ω hω)
  rw [FiniteTime.clamp_val N n hn, observed_auxLaw] at hm
  exact hm

theorem observed_maxCost (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) (ω : Ω) :
    CodedProcess.poolMovement obs (observedPools hθ x₀ P obs Y href) N ω =
      TransferGeometry.maxCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N := by
  unfold CodedProcess.poolMovement TransferGeometry.maxCost
  simp only [observedPools_spec]
  exact FiniteTime.sum_range (fun t => ∑ i, PoolKernel.movement
    (pools hθ x₀ (Features.posteriors P obs Y ω) t i) (pools hθ x₀ (Features.posteriors P obs Y ω) (t + 1) i))

theorem observed_radiusCost (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) (ω : Ω) :
    CodedProcess.radiusMovement obs (observedPools hθ x₀ P obs Y href) N ω =
      TransferGeometry.radiusCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N := by
  have he (i : Fin k) : (fun n => observedPools hθ x₀ P obs Y href n (obs n ω) i) =
      fun n => pools hθ x₀ (Features.posteriors P obs Y ω) n i := by funext n; rw [observedPools_spec]
  unfold CodedProcess.radiusMovement TransferGeometry.radiusCost
  simp only [he]
  exact FiniteTime.sum_range (fun t => ∑ i, QuantizedPools.changeRadius
    (fun n => pools hθ x₀ (Features.posteriors P obs Y ω) n i) t)

theorem hiddenAux_movement (hθ : 0 < θ) (x₀ : Config X) (P : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (Y : ℕ → Ω → Config X) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) :
    (sampleLaw hθ x₀ P obs Y href N).expect
      (fun s => TransferGeometry.movement (fun n => hiddenAux hθ x₀ P obs Y href N n s) N) ≤
      144 * TrackerWeights.M θ * P.expect (fun ω => TransferGeometry.movement (fun n => Y n ω) N) +
        (160 * TrackerWeights.M θ - 8) *
          P.expect (fun ω => TransferGeometry.poolCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N) := by
  have hm := CodedProcess.movement P obs href (observedPools hθ x₀ P obs Y href) Y x₀ (fun _ _ _ => rfl) N
  have hmaxfun : CodedProcess.poolMovement obs (observedPools hθ x₀ P obs Y href) N =
      fun ω => TransferGeometry.maxCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N :=
    funext (observed_maxCost hθ x₀ P obs Y href N)
  have hradfun : CodedProcess.radiusMovement obs (observedPools hθ x₀ P obs Y href) N =
      fun ω => TransferGeometry.radiusCost (pools hθ x₀ (Features.posteriors P obs Y ω)) N :=
    funext (observed_radiusCost hθ x₀ P obs Y href N)
  have hfin (ω : Ω) : (∑ t : Fin N, d1 (Y t.val ω) (Y (t.val + 1) ω)) =
      ∑ t ∈ Finset.range N, d1 (Y t ω) (Y (t + 1) ω) :=
    FiniteTime.sum_range (fun t => d1 (Y t ω) (Y (t + 1) ω))
  simp only [hmaxfun, hradfun, hfin] at hm
  have he (s : Ω × Paths X N) : TransferGeometry.movement (fun n => hiddenAux hθ x₀ P obs Y href N n s) N =
      ∑ t : Fin N, d1 (CodedProcess.state obs href (observedPools hθ x₀ P obs Y href) t.castSucc s)
        (CodedProcess.state obs href (observedPools hθ x₀ P obs Y href) t.succ s) := FiniteTime.movement d1 _
  simp only [he]
  have hmax := P.expect_mono (fun ω => TransferGeometry.maxCost_le (pools hθ x₀ (Features.posteriors P obs Y ω)) N)
  have hr := P.expect_mono (fun ω => TransferGeometry.radiusCost_le (pools hθ x₀ (Features.posteriors P obs Y ω))
    (pools_initial hθ x₀ _) N)
  rw [FiniteLaw.expect_mul] at hr
  have hcast : ((TrackerWeights.M θ - 1 : ℕ) : ℝ) = (TrackerWeights.M θ : ℝ) - 1 := by
    rw [Nat.cast_sub (TrackerWeights.M_pos θ), Nat.cast_one]
  rw [hcast] at hr
  have hmul := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ 144 * TrackerWeights.M θ + 8 by positivity)
  change (sampleLaw hθ x₀ P obs Y href N).expect _ ≤ _ at hm
  change _ ≤ 144 * TrackerWeights.M θ * P.expect (fun ω => ∑ n ∈ Finset.range N, d1 (Y n ω) (Y (n + 1) ω)) + _
  linarith

end MovingConverter
end GeneralizedKServer.UpperBound

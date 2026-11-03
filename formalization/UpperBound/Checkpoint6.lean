module

public import UpperBound.CodedProcess
public import UpperBound.PoolRationality
public import UpperBound.Checkpoint5

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Checkpoint 6: moving-pool retraction and fixed finite ultrametric geometry

The process below is the same explicitly constructed law in every field.
Its full posterior retains the original coordinate correlations. The finite
radial targets are fixed from the original metrics, independently of the horizon.
Only the original observations are revealed. All codes and decoding maps are
functions of those observations and past state.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

theorem fixed_pool_geometry {X : Type*} [MetricSpace X] [Fintype X] {P : ℕ} [NeZero P]
    (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) :
    (∀ t i j, dist (QuantizedPools.code A t i) (QuantizedPools.code A t j) = QuantizedPools.hierarchy A t i j) ∧
    (∀ t i j, dist (QuantizedPools.code A t i) (QuantizedPools.code A t j) ≤ 8 * dist (A t i) (A t j)) ∧
    (∀ t i j, dist (A t i) (A t j) ≤ (P - 1 : ℕ) * dist (QuantizedPools.code A t i) (QuantizedPools.code A t j)) ∧
    (∀ t j, dist (QuantizedPools.code A t j) (QuantizedPools.code A (t + 1) j) ≤ QuantizedPools.changeRadius A t) ∧
    (∀ t (p q : QuantizedPools.Target X P),
      dist (QuantizedPools.decode A t p) (QuantizedPools.decode A (t + 1) q) ≤
        PoolKernel.movement (A t) (A (t + 1)) + (P - 1 : ℕ) * (dist p q + QuantizedPools.changeRadius A t)) ∧
    (∀ N, (∑ t ∈ Finset.range N, QuantizedPools.changeRadius A t) ≤
      16 * (P - 1 : ℕ) * ∑ t ∈ Finset.range N, ∑ j, dist (A t j) (A (t + 1) j)) :=
  ⟨QuantizedPools.code_distance A, QuantizedPools.code_upper A h₀, QuantizedPools.code_lower A h₀,
    QuantizedPools.code_step A, QuantizedPools.decode_step A h₀, QuantizedPools.total_change_budget A h₀⟩

namespace CodedProcess
open MovingPools
universe u v w
variable {k D P : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

/-- The same actual law and actual causal encoding certify every property. -/
structure Certificate (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (r : ℕ → O → Request X D) (x₀ : Config X) (θ : ℝ) (N : ℕ) : Prop where
  projected : MovingPools.Certificate P₀ (fun t => obs t.val) (fun t => A t.val) (fun t => Y t.val)
    (fun t => r t.val) x₀ θ (law P₀ obs A Y N)
  posterior : ∀ (t : Fin (N + 1)) o, P₀.map (obs t.val) o ≠ 0 →
    (law P₀ obs A Y N).conditionalLaw (obs t.val ∘ Prod.fst) o (state obs href A t) =
      codedLaw (A t.val o) (encoding obs href A t.val o) (P₀.conditionalLaw (obs t.val) o (Y t.val))
  service : ∀ (t : Fin (N + 1)) o, P₀.map (obs t.val) o ≠ 0 →
    1 - D * θ ≤ ((law P₀ obs A Y N).conditionalLaw (obs t.val ∘ Prod.fst) o (state obs href A t)).mass
      (fun z => Serves z (codedCross (A t.val o) (encoding obs href A t.val o) (r t.val o).options))
  start : ∀ s, state obs href A (0 : Fin (N + 1)) s = fun _ => QuantizedPools.zeroTarget
  movement : (law P₀ obs A Y N).expect (fun s => ∑ t : Fin N,
      d1 (state obs href A t.castSucc s) (state obs href A t.succ s)) ≤
    144 * P * (P₀.expect (fun ω => ∑ t : Fin N, d1 (Y t.val ω) (Y (t.val + 1) ω)) +
      P₀.expect (poolMovement obs A N)) + 8 * P₀.expect (poolMovement obs A N) +
        P₀.expect (radiusMovement obs A N)

theorem verified (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (r : ℕ → O → Request X D) (x₀ : Config X) {θ : ℝ} (hθ : 0 ≤ θ)
    (hA : ∀ o i j, A 0 o i j = x₀ i)
    (hcover : ∀ t o, P₀.map (obs t) o ≠ 0 → ∀ i y,
      θ ≤ ((P₀.conditionalLaw (obs t) o (Y t)).map (fun x => x i)) y → ∃ j, A t o i j = y)
    (hserve : ∀ t o, P₀.map (obs t) o ≠ 0 →
      (P₀.conditionalLaw (obs t) o (Y t)).mass (fun x => Serves x (r t o).options) = 1)
    (N : ℕ) : Certificate P₀ obs href A Y r x₀ θ N := by
  refine ⟨extendedLaw_certificate P₀ _ _ _ _ x₀ hθ hA (fun t => hcover t.val)
    (fun t => hserve t.val), CodedProcess.posterior P₀ obs href A Y N, ?_,
    CodedProcess.start obs href A, CodedProcess.movement P₀ obs href A Y x₀ hA N⟩
  intro t o ho
  exact extendedLaw_coded_service P₀ _ _ _ _ t o ho (r t.val o) hθ (hcover _ _ ho) (hserve _ _ ho)

end CodedProcess
end GeneralizedKServer.UpperBound

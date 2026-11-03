module

public import UpperBound.ObservedCode
public import UpperBound.PoolTraceMovement

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One projected process, encoded by the actual causal finite-target construction -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem expect_mono_support {S : Type*} [Fintype S] (p : FiniteLaw S) (f g : S → ℝ)
    (h : ∀ s, p s ≠ 0 → f s ≤ g s) : p.expect f ≤ p.expect g := by
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : p s = 0
  · simp [hs]
  · exact mul_le_mul_of_nonneg_left (h s hs) (p.nonneg s)

end FiniteLaw
namespace CodedProcess
open MovingPools
universe u v w
variable {k D P : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

abbrev Targets (X : Fin k → Type u) [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] (P : ℕ) :=
  fun i => QuantizedPools.Target (X i) P

def encoding (obs : ℕ → Ω → O) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (A : ℕ → O → Pool X P) (n : ℕ) (o : O) : ∀ i, X i → Targets X P i :=
  fun i => ObservedCode.encode obs href (fun t o => A t o i) n o

def law (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (N : ℕ) : FiniteLaw (Ω × Paths X N) :=
  extendedLaw P₀ (fun t => obs t.val) (fun t => A t.val) (fun t => Y t.val)

def state (obs : ℕ → Ω → O) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (A : ℕ → O → Pool X P) {N : ℕ} (t : Fin (N + 1)) (s : Ω × Paths X N) : Config (Targets X P) :=
  codedAtTime (fun t => obs t.val) (fun t => encoding obs href A t.val) t s

omit [Fintype Ω] [Fintype O] in
theorem state_spec (obs : ℕ → Ω → O) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (A : ℕ → O → Pool X P) {N : ℕ} (t : Fin (N + 1)) (s : Ω × Paths X N) (i : Fin k) :
    state obs href A t s i =
      QuantizedPools.encode (fun n => A n (obs n s.1) i) t.val (atTime s.2 t i) :=
  ObservedCode.encode_spec obs href _ _ _ _

omit [Fintype Ω] [Fintype O] in
theorem start (obs : ℕ → Ω → O) (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))
    (A : ℕ → O → Pool X P) {N : ℕ} (s : Ω × Paths X N) :
    state obs href A 0 s = fun _ => QuantizedPools.zeroTarget := by
  funext i
  rw [state_spec]
  exact QuantizedPools.encode_initial _ _

theorem posterior (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (N : ℕ) (t : Fin (N + 1)) (o : O) (ho : P₀.map (obs t.val) o ≠ 0) :
    (law P₀ obs A Y N).conditionalLaw (obs t.val ∘ Prod.fst) o (state obs href A t) =
      codedLaw (A t.val o) (encoding obs href A t.val o) (P₀.conditionalLaw (obs t.val) o (Y t.val)) :=
  extendedLaw_coded_posterior P₀ _ _ _ _ t o ho

def poolMovement (obs : ℕ → Ω → O) (A : ℕ → O → Pool X P) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ t : Fin N, ∑ i, PoolKernel.movement (A t.val (obs t.val ω) i) (A (t.val + 1) (obs (t.val + 1) ω) i)

def radiusMovement (obs : ℕ → Ω → O) (A : ℕ → O → Pool X P) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ t : Fin N, ∑ i, QuantizedPools.changeRadius (fun n => A n (obs n ω) i) t.val

omit [Fintype O] in
theorem fst_expect (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (N : ℕ) (f : Ω → ℝ) :
    (law P₀ obs A Y N).expect (fun s => f s.1) = P₀.expect f := by
  unfold law extendedLaw
  rw [FiniteLaw.extendKernel_expect]
  simp only [FiniteLaw.expect_const]

omit [Fintype O] in
theorem movement (P₀ : FiniteLaw Ω) (obs : ℕ → Ω → O)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (A : ℕ → O → Pool X P)
    (Y : ℕ → Ω → Config X) (x₀ : Config X) (hA : ∀ o i j, A 0 o i j = x₀ i) (N : ℕ) :
    (law P₀ obs A Y N).expect (fun s => ∑ t : Fin N,
      d1 (state obs href A t.castSucc s) (state obs href A t.succ s)) ≤
      144 * P * (P₀.expect (fun ω => ∑ t : Fin N, d1 (Y t.val ω) (Y (t.val + 1) ω)) +
        P₀.expect (poolMovement obs A N)) + 8 * P₀.expect (poolMovement obs A N) +
          P₀.expect (radiusMovement obs A N) := by
  have hp := (law P₀ obs A Y N).expect_mono_support
    (fun s => ∑ t : Fin N, d1 (state obs href A t.castSucc s) (state obs href A t.succ s))
    (fun s => 8 * (∑ t : Fin N, d1 (atTime s.2 t.castSucc) (atTime s.2 t.succ)) +
      8 * poolMovement obs A N s.1 + radiusMovement obs A N s.1) ?_
  · simp only [FiniteLaw.expect_add, FiniteLaw.expect_mul, fst_expect] at hp
    have hm := extendedLaw_movement P₀ (fun t : Fin (N + 1) => obs t.val)
      (fun t => A t.val) (fun t => Y t.val)
    change (law P₀ obs A Y N).expect _ ≤ 18 * P *
      (P₀.expect (fun ω => ∑ t : Fin N, d1 (Y t.val ω) (Y (t.val + 1) ω)) +
        P₀.expect (poolMovement obs A N)) at hm
    linarith
  · intro s hs
    have hsupport (t : Fin (N + 1)) (i : Fin k) : ∃ j, A t.val (obs t.val s.1) i j = atTime s.2 t i :=
      pathLaw_supported _ _ s.2 (mul_ne_zero_iff.mp hs).2 t i
    simp only [d1, poolMovement, radiusMovement, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    simp only [state_spec]
    exact QuantizedPools.encode_step (fun n => A n (obs n s.1) i)
      (fun a b => (hA _ i a).trans (hA _ i b).symm) t.val _ _ (hsupport t.castSucc i) (hsupport t.succ i)

end CodedProcess
end GeneralizedKServer.UpperBound

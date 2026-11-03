module

public import UpperBound.ProjectedPath

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Joint certificate for one actual projected process

Observation classes of zero mass are excluded from normalized posterior claims.
The weighted identity in `FiniteLaw.extendKernel_conditional_weighted` also covers
these classes. Added kernel randomness is never included in the observation.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem Refines.pullback {Ω O O' S : Type*} {coarse : Ω → O} {fine : Ω → O'}
    (h : Refines coarse fine) (f : S → Ω) : Refines (coarse ∘ f) (fine ∘ f) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, rfl⟩

theorem conditionalLaw_map {Ω O S T : Type*} [Fintype Ω] [Fintype O] [Fintype S] [Fintype T]
    (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (Z : Ω → S) (E : S → T) :
    p.conditionalLaw obs o (E ∘ Z) = (p.conditionalLaw obs o Z).map E := by
  unfold conditionalLaw
  exact (map_map _ _ _).symm

end FiniteLaw
namespace MovingPools
universe u v w
variable {k D P N : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

structure Certificate (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X)
    (r : Fin (N + 1) → O → Request X D) (x₀ : Config X) (θ : ℝ)
    (Q : FiniteLaw (Ω × Paths X N)) : Prop where
  observation : ∀ t, Q.map (obs t ∘ Prod.fst) = P₀.map (obs t)
  posterior : ∀ t o, P₀.map (obs t) o ≠ 0 →
    Q.conditionalLaw (obs t ∘ Prod.fst) o (fun s => atTime s.2 t) =
      projectedLaw (A t o) (P₀.conditionalLaw (obs t) o (Y t))
  service : ∀ t o, P₀.map (obs t) o ≠ 0 →
    1 - D * θ ≤ (Q.conditionalLaw (obs t ∘ Prod.fst) o (fun s => atTime s.2 t)).mass
      (fun z => Serves z (retained (A t o) (r t o).options))
  supported : ∀ s, Q s ≠ 0 → ∀ t i, ∃ j, A t (obs t s.1) i j = atTime s.2 t i
  start : ∀ s, Q s ≠ 0 → atTime s.2 0 = x₀
  movement : Q.expect (fun s => ∑ t : Fin N, d1 (atTime s.2 t.castSucc) (atTime s.2 t.succ)) ≤
    18 * P * (P₀.expect (fun ω => ∑ t : Fin N, d1 (Y t.castSucc ω) (Y t.succ ω)) +
      P₀.expect (fun ω => ∑ t : Fin N, ∑ i,
        PoolKernel.movement (A t.castSucc (obs t.castSucc ω) i) (A t.succ (obs t.succ ω) i)))

theorem extendedLaw_certificate (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X)
    (r : Fin (N + 1) → O → Request X D) (x₀ : Config X) {θ : ℝ} (hθ : 0 ≤ θ)
    (hA : ∀ o i j, A 0 o i j = x₀ i)
    (hcover : ∀ t o, P₀.map (obs t) o ≠ 0 → ∀ i y,
      θ ≤ ((P₀.conditionalLaw (obs t) o (Y t)).map (fun x => x i)) y → ∃ j, A t o i j = y)
    (hserve : ∀ t o, P₀.map (obs t) o ≠ 0 →
      (P₀.conditionalLaw (obs t) o (Y t)).mass (fun x => Serves x (r t o).options) = 1) :
    Certificate P₀ obs A Y r x₀ θ (extendedLaw P₀ obs A Y) := by
  refine ⟨extendedLaw_observation P₀ obs A Y, extendedLaw_posterior P₀ obs A Y, ?_, ?_,
    extendedLaw_start P₀ obs A Y x₀ hA, extendedLaw_movement P₀ obs A Y⟩
  · intro t o ho
    rw [extendedLaw_posterior P₀ obs A Y t o ho]
    exact projected_service _ _ _ hθ (hcover t o ho) (hserve t o ho)
  · intro s hs t i
    exact pathLaw_supported _ _ s.2 (mul_ne_zero_iff.mp hs).2 t i

end MovingPools
end GeneralizedKServer.UpperBound

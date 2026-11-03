module

public import UpperBound.PoolTransport
public import UpperBound.PoolService
public import UpperBound.KernelExtension
public import UpperBound.TreeGluing

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One finite hidden path with the full projected posterior and movement bound -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem map_ne_zero {A B : Type*} [Fintype A] [Fintype B]
    (p : FiniteLaw A) (f : A → B) (a : A) (ha : p a ≠ 0) : p.map f (f a) ≠ 0 := by
  intro h
  exact ha (p.prob_zero_of_mass_zero (E := fun b => f b = f a) h rfl)

end FiniteLaw

namespace MovingPools
universe u v w
variable {k P N : ℕ} [NeZero P] {X : Fin k → Type u}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

abbrev Paths (X : Fin k → Type u) (N : ℕ) := ∀ i, Fin (N + 1) → X i

def coordinatePath (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) (i : Fin k) :
    FiniteLaw (Fin (N + 1) → X i) :=
  (exists_optimal_path_law N (fun t => PoolKernel.law (A t i) (Y t i)) dist).choose

theorem coordinatePath_marginal (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X)
    (i : Fin k) (t : Fin (N + 1)) :
    (coordinatePath A Y i).map (fun s => s t) = PoolKernel.law (A t i) (Y t i) :=
  (exists_optimal_path_law N (fun t => PoolKernel.law (A t i) (Y t i)) dist).choose_spec.1 t

theorem coordinatePath_cost (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) (i : Fin k) :
    (coordinatePath A Y i).expect (fun s => ∑ t : Fin N, dist (s t.castSucc) (s t.succ)) =
      ∑ t : Fin N, W1 dist (PoolKernel.law (A t.castSucc i) (Y t.castSucc i)) (PoolKernel.law (A t.succ i) (Y t.succ i)) :=
  (exists_optimal_path_law N (fun t => PoolKernel.law (A t i) (Y t i)) dist).choose_spec.2

def pathLaw (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) : FiniteLaw (Paths X N) :=
  FiniteLaw.pi (coordinatePath A Y)

def atTime (s : Paths X N) (t : Fin (N + 1)) : Config X := fun i => s i t

theorem pathLaw_marginal (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) (t : Fin (N + 1)) :
    (pathLaw A Y).map (fun s => atTime s t) = FiniteLaw.pi (fun i => PoolKernel.law (A t i) (Y t i)) := by
  change (FiniteLaw.pi (coordinatePath A Y)).map (fun s i => s i t) = _
  rw [FiniteLaw.pi_map (coordinatePath A Y) (fun i (s : Fin (N + 1) → X i) => s t)]
  simp only [coordinatePath_marginal]

theorem pathLaw_cost (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) :
    (pathLaw A Y).expect (fun s => ∑ t : Fin N, d1 (atTime s t.castSucc) (atTime s t.succ)) =
      ∑ i, ∑ t : Fin N, W1 dist (PoolKernel.law (A t.castSucc i) (Y t.castSucc i)) (PoolKernel.law (A t.succ i) (Y t.succ i)) := by
  have he (s : Paths X N) : (∑ t : Fin N, d1 (atTime s t.castSucc) (atTime s t.succ)) =
      ∑ i, ∑ t : Fin N, dist (s i t.castSucc) (s i t.succ) := by
    unfold d1 atTime
    exact Finset.sum_comm
  simp only [he, FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm := congrArg (fun p : FiniteLaw (Fin (N + 1) → X i) =>
    p.expect (fun s => ∑ t : Fin N, dist (s t.castSucc) (s t.succ)))
      (FiniteLaw.pi_marginal (coordinatePath A Y) i)
  try dsimp only at hm
  rw [FiniteLaw.expect_map, coordinatePath_cost, FiniteLaw.expect_sum] at hm
  exact hm

theorem pathLaw_movement (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X) :
    (pathLaw A Y).expect (fun s => ∑ t : Fin N, d1 (atTime s t.castSucc) (atTime s t.succ)) ≤
      18 * P * ((∑ t : Fin N, d1 (Y t.castSucc) (Y t.succ)) +
        ∑ t : Fin N, ∑ i, PoolKernel.movement (A t.castSucc i) (A t.succ i)) := by
  rw [pathLaw_cost]
  calc
    _ ≤ ∑ i, ∑ t : Fin N, 18 * P * (dist (Y t.castSucc i) (Y t.succ i) + PoolKernel.movement (A t.castSucc i) (A t.succ i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun t _ => PoolKernel.moving_retraction _ _ _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [d1, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

def extendedLaw (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X) : FiniteLaw (Ω × Paths X N) :=
  P₀.extendKernel (fun ω => pathLaw (fun t => A t (obs t ω)) (fun t => Y t ω))

theorem extendedLaw_observation (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X) (t : Fin (N + 1)) :
    (extendedLaw P₀ obs A Y).map (obs t ∘ Prod.fst) = P₀.map (obs t) :=
  FiniteLaw.extendKernel_observation _ _ _

theorem extendedLaw_posterior (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X)
    (t : Fin (N + 1)) (o : O) (ho : P₀.map (obs t) o ≠ 0) :
    (extendedLaw P₀ obs A Y).conditionalLaw (obs t ∘ Prod.fst) o (fun s => atTime s.2 t) =
      projectedLaw (A t o) (P₀.conditionalLaw (obs t) o (Y t)) := by
  have h := FiniteLaw.extendKernel_posterior P₀
    (fun ω => pathLaw (fun t => A t (obs t ω)) (fun t => Y t ω)) (obs t) (fun s => atTime s.2 t)
    (fun o ω => FiniteLaw.pi (fun i => PoolKernel.law (A t o i) (Y t ω i)))
    (fun ω => pathLaw_marginal _ _ t) o ho
  change (extendedLaw P₀ obs A Y).conditionalLaw (obs t ∘ Prod.fst) o (fun s => atTime s.2 t) =
    ((P₀.fiber (obs t) o).map (Y t)).bind (fun x => FiniteLaw.pi (fun i => PoolKernel.law (A t o i) (x i)))
  rw [FiniteLaw.map_bind]
  exact h

omit [Fintype O] in
theorem extendedLaw_movement (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X) :
    (extendedLaw P₀ obs A Y).expect (fun s => ∑ t : Fin N, d1 (atTime s.2 t.castSucc) (atTime s.2 t.succ)) ≤
      18 * P * (P₀.expect (fun ω => ∑ t : Fin N, d1 (Y t.castSucc ω) (Y t.succ ω)) +
        P₀.expect (fun ω => ∑ t : Fin N, ∑ i, PoolKernel.movement (A t.castSucc (obs t.castSucc ω) i) (A t.succ (obs t.succ ω) i))) := by
  change (P₀.extendKernel _).expect _ ≤ _
  rw [FiniteLaw.extendKernel_expect, ← FiniteLaw.expect_add, ← FiniteLaw.expect_mul]
  exact P₀.expect_mono (fun ω => pathLaw_movement _ _)

theorem pathLaw_supported (A : Fin (N + 1) → Pool X P) (Y : Fin (N + 1) → Config X)
    (s : Paths X N) (hs : pathLaw A Y s ≠ 0) (t : Fin (N + 1)) (i : Fin k) :
    ∃ j, A t i j = atTime s t i := by
  have hm := FiniteLaw.map_ne_zero (pathLaw A Y) (fun s => atTime s t) s hs
  rw [pathLaw_marginal] at hm
  exact (PoolKernel.law_support _ _ _ (FiniteLaw.pi_support _ _ hm i)).1

omit [Fintype O] in
theorem extendedLaw_start (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X) (x₀ : Config X)
    (hA : ∀ o i j, A 0 o i j = x₀ i) (s : Ω × Paths X N)
    (hs : extendedLaw P₀ obs A Y s ≠ 0) : atTime s.2 0 = x₀ := by
  have hp : pathLaw (fun t => A t (obs t s.1)) (fun t => Y t s.1) s.2 ≠ 0 :=
    (mul_ne_zero_iff.mp hs).2
  funext i
  obtain ⟨j, hj⟩ := pathLaw_supported _ _ s.2 hp 0 i
  exact hj.symm.trans (hA _ _ j)

end MovingPools
end GeneralizedKServer.UpperBound

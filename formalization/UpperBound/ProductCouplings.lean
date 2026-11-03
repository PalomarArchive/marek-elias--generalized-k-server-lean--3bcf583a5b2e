module

public import UpperBound.FiniteProducts
public import UpperBound.MaximalCoupling

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Independent products of couplings and the tensor variation inequality -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {A : I → Type v} {B : I → Type w} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

namespace FiniteLaw

@[simp] theorem pi_apply (p : ∀ i, FiniteLaw (A i)) (x : (i : I) → A i) :
    pi p x = ∏ i, p i (x i) := rfl

theorem pi_map (p : ∀ i, FiniteLaw (A i)) (f : ∀ i, A i → B i) :
    (pi p).map (fun x i => f i (x i)) = pi (fun i => (p i).map (f i)) := by
  ext y
  simp only [pi, FiniteLaw.map]
  change (∑ x : (i : I) → A i, if (fun i => f i (x i)) = y then ∏ i, p i (x i) else 0) =
    ∏ i, ∑ a : A i, if f i a = y i then p i a else 0
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_ite_zero]
  congr 1
  exact propext (funext_iff)

end FiniteLaw

namespace Coupling

def pi {p : ∀ i, FiniteLaw (A i)} {q : ∀ i, FiniteLaw (B i)} (G : ∀ i, Coupling (p i) (q i)) :
    Coupling (FiniteLaw.pi p) (FiniteLaw.pi q) where
  joint := (FiniteLaw.pi (fun i => (G i).joint)).map (fun x => (fun i => (x i).1, fun i => (x i).2))
  fst := by
    rw [FiniteLaw.map_map]
    change (FiniteLaw.pi (fun i => (G i).joint)).map (fun x i => Prod.fst (x i)) = _
    rw [FiniteLaw.pi_map]
    simp only [Coupling.fst]
  snd := by
    rw [FiniteLaw.map_map]
    change (FiniteLaw.pi (fun i => (G i).joint)).map (fun x i => Prod.snd (x i)) = _
    rw [FiniteLaw.pi_map]
    simp only [Coupling.snd]

theorem pi_coordinate {p : ∀ i, FiniteLaw (A i)} {q : ∀ i, FiniteLaw (B i)}
    (G : ∀ i, Coupling (p i) (q i)) (i : I) :
    (pi G).joint.map (fun xy => (xy.1 i, xy.2 i)) = (G i).joint := by
  change ((FiniteLaw.pi (fun i => (G i).joint)).map _).map _ = _
  rw [FiniteLaw.map_map]
  exact FiniteLaw.pi_marginal _ i

end Coupling

/-- Independent product laws are used here explicitly; arbitrary joint laws
are never replaced by products of their marginals. -/
theorem totalVariation_pi_le (p q : ∀ i, FiniteLaw (A i)) :
    (FiniteLaw.pi p).totalVariation (FiniteLaw.pi q) ≤ ∑ i, (p i).totalVariation (q i) := by
  let G := fun i => Coupling.maximal (p i) (q i)
  have he : (fun xy : ((i : I) → A i) × ((i : I) → A i) => xy.1 ≠ xy.2) =
      (fun xy => ∃ i, xy.1 i ≠ xy.2 i) := by
    funext xy
    exact propext Function.ne_iff
  calc
    _ ≤ (Coupling.pi G).joint.mass (fun xy => xy.1 ≠ xy.2) := Coupling.totalVariation_le_mismatch _
    _ ≤ ∑ i, (Coupling.pi G).joint.mass (fun xy => xy.1 i ≠ xy.2 i) := by
      rw [he]
      exact FiniteLaw.mass_union_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun law => law.mass (fun ab : A i × A i => ab.1 ≠ ab.2)) (Coupling.pi_coordinate G i)
      try dsimp only at h
      rw [FiniteLaw.mass_map] at h
      exact h.trans (Coupling.maximal_mismatch (p i) (q i))

end GeneralizedKServer.UpperBound

module

public import UpperBound.Causality
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Full joint configuration laws and the causal converter interface

Independent coordinate kernels are applied conditionally on the full hidden
configuration. The outside mixture retains correlations between coordinates.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

universe u v w
variable {k D : ℕ} {X : Fin k → Type u} {Y : Fin k → Type v}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

abbrev JointLaw (X : Fin k → Type u) [∀ i, Fintype (X i)] := FiniteLaw (Config X)

/-- This type instantiates the checkpoint-1 rule with the full joint law.
No hidden realization or comparison coupling is passed to the transition. -/
abbrev JointLawRule (X : Fin k → Type u) [∀ i, Fintype (X i)] (D : ℕ) (S : Type w) :=
  CausalRule X D (JointLaw X) S

def servingMass (μ : JointLaw X) (r : Request X D) : ℝ :=
  μ.mass (fun x => Serves x r.options)

def applyCoordinateKernels (μ : JointLaw X) (K : ∀ i, X i → FiniteLaw (Y i)) : JointLaw Y :=
  μ.bind (fun x => FiniteLaw.pi (fun i => K i (x i)))

theorem applyCoordinateKernels_prob (μ : JointLaw X) (K : ∀ i, X i → FiniteLaw (Y i)) (y : Config Y) :
    applyCoordinateKernels μ K y = ∑ x, μ x * ∏ i, K i (x i) (y i) := rfl

theorem applyCoordinateKernels_marginal (μ : JointLaw X) (K : ∀ i, X i → FiniteLaw (Y i)) (i : Fin k) :
    (applyCoordinateKernels μ K).map (fun y => y i) = (μ.map (fun x => x i)).bind (K i) := by
  unfold applyCoordinateKernels
  rw [FiniteLaw.bind_map, FiniteLaw.map_bind]
  congr 1
  funext x
  exact FiniteLaw.pi_marginal _ i

end GeneralizedKServer.UpperBound

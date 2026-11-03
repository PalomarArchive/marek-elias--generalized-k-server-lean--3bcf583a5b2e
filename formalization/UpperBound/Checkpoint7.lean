module

public import UpperBound.DeterministicReplay
public import UpperBound.BudgetRemoval
public import UpperBound.UltrametricClosure

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Checkpoint 7: the unconditional strict baseline finite-metric theorem

The original-server comparator has the same prescribed start. The deterministic
policy is fixed before the request word and receives no horizon. All conversion,
minimax, and restart obligations are discharged by the preceding construction.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound
universe u

theorem baseline_finite : BaselineFiniteTarget.{u} := by
  intro k D hk hD X _ _ s
  letI (i : Fin k) : Fintype (X i) := Fintype.ofFinite (X i)
  have hh : HorizonTarget s D (Constants.C_H k D) := fun N =>
    ⟨DeterministicReplay.horizon hk hD s N, DeterministicReplay.horizon_competitive hk hD s N⟩
  have h := BudgetRemoval.remove_horizon s (Constants.one_le_C_H hk D) hh
  rwa [Constants.six_C_H] at h

theorem baseline_finite_instance {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, StrictCompetitive A (Constants.factor k D) :=
  baseline_finite k D hk hD X s

theorem baseline_finite_lazy {k D : ℕ} (hk : 0 < k) (hD : 0 < D)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)] (s : Config X) :
    ∃ A : OnlineAlg s D, IsLazy A ∧ StrictCompetitive A (Constants.factor k D) :=
  (instanceTarget_iff_lazy s _).mp (baseline_finite_instance hk hD s)

end GeneralizedKServer.UpperBound

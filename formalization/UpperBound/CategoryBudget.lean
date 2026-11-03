module

public import UpperBound.Constants

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Parameterized category budget, allowing the later balanced refinement -/

open scoped BigOperators
namespace GeneralizedKServer.UpperBound

def CategoryBound (k D : ℕ) (Γ : ℝ) (F : ℕ := Constants.F k D) : Prop :=
  ∀ q : Fin k → ℕ, (∑ i, q i) ≤ D * F →
    (∏ i, (1 + 2 * q i : ℝ)) ≤ Γ

theorem CategoryBound.nonneg {k D F : ℕ} {Γ : ℝ} (h : CategoryBound k D Γ F) : 0 ≤ Γ := by
  have hh := h (fun _ => 0) (by simp)
  simpa using! le_trans (by positivity : (0 : ℝ) ≤ ∏ _i : Fin k, (1 + 2 * (0 : ℕ) : ℝ)) hh

theorem CategoryBound.baseline (k D : ℕ) : CategoryBound k D (Constants.gamma k D) := by
  intro q hq
  calc
    _ ≤ ∏ _i : Fin k, (1 + 2 * (D * Constants.F k D : ℕ) : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      have hn : q i ≤ D * Constants.F k D :=
        (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hq
      have hr : (q i : ℝ) ≤ (D * Constants.F k D : ℕ) := by exact_mod_cast hn
      linarith
    _ = _ := by simp [Constants.gamma, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_assoc]

theorem CategoryBound.mono {k D F : ℕ} {Γ Γ' : ℝ} (h : CategoryBound k D Γ F) (h' : Γ ≤ Γ') :
    CategoryBound k D Γ' F := fun q hq => (h q hq).trans h'

end GeneralizedKServer.UpperBound

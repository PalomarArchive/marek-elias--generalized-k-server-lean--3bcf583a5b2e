module

public import UpperBound.MovingConverter

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Legal completion of supplied laws at impossible histories -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw
variable {A : Type*} [Fintype A]

theorem mass_pure (a : A) (E : A → Prop) (ha : E a) : (pure a).mass E = 1 := by
  rw [mass_eq_expect, expect_pure]
  simp [ha]

end FiniteLaw
namespace LegalSupply
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]

def complete (x₀ : Config X) (raw : List (Request X D) → JointLaw X)
    (hist : List (Request X D)) : JointLaw X :=
  match hist.getLast? with
  | none => FiniteLaw.pure x₀
  | some r => if servingMass (raw hist) r = 1 then raw hist else FiniteLaw.pure (response x₀ r)

@[simp] theorem initial (x₀ : Config X) (raw : List (Request X D) → JointLaw X) :
    complete x₀ raw [] = FiniteLaw.pure x₀ := rfl

theorem service (x₀ : Config X) (raw : List (Request X D) → JointLaw X)
    (hist : List (Request X D)) (r : Request X D) : servingMass (complete x₀ raw (hist ++ [r])) r = 1 := by
  have he : (hist ++ [r]).getLast? = some r := by simp
  simp only [complete, he]
  split
  · assumption
  · exact FiniteLaw.mass_pure (response x₀ r) (fun x => Serves x r.options) (response_serves x₀ r)

theorem eq_raw (x₀ : Config X) (raw : List (Request X D) → JointLaw X)
    (hist : List (Request X D)) (r : Request X D) (h : servingMass (raw (hist ++ [r])) r = 1) :
    complete x₀ raw (hist ++ [r]) = raw (hist ++ [r]) := by simp [complete, h]

end LegalSupply
end GeneralizedKServer.UpperBound

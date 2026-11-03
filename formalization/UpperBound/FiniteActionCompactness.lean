module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Compactness of constraints depending on finitely many finite actions

Only the action alphabet receives a discrete topology. The history set and
request points require no topology, countability, or compactness assumptions.
-/

noncomputable section
namespace GeneralizedKServer.UpperBound.FiniteActionCompactness
universe u v w
variable {H : Type u} {A : Type v} {I : Type w} [Finite A]

theorem exists_assignment (P : I → (H → A) → Prop)
    (hlocal : ∀ i, ∃ S : Finset H, ∀ a b : H → A,
      (∀ h ∈ S, a h = b h) → (P i a ↔ P i b))
    (hfinite : ∀ S : Finset I, ∃ a : H → A, ∀ i ∈ S, P i a) :
    ∃ a : H → A, ∀ i, P i a := by
  classical
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  have hclosed (i : I) : IsClosed {a : H → A | P i a} := by
    obtain ⟨S, hS⟩ := hlocal i
    let restrict : (H → A) → (S → A) := fun a h => a h.val
    have hcont : Continuous restrict := continuous_pi (fun h => continuous_apply h.val)
    let Q : Set (S → A) := {b | ∃ a : H → A, restrict a = b ∧ P i a}
    have hQ : IsClosed Q := (Set.toFinite Q).isClosed
    have he : {a : H → A | P i a} = restrict ⁻¹' Q := by
      ext a
      constructor
      · intro ha
        exact ⟨a, rfl, ha⟩
      · rintro ⟨b, hb, hPb⟩
        apply (hS b a (fun h hh => congrFun hb ⟨h, hh⟩)).mp hPb
    rw [he]
    exact hQ.preimage hcont
  have hne : (⋂ i, {a : H → A | P i a}).Nonempty :=
    CompactSpace.iInter_nonempty hclosed (fun S => by
      obtain ⟨a, ha⟩ := hfinite S
      exact ⟨a, by simp only [Set.mem_iInter, Set.mem_setOf_eq]; exact ha⟩)
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, Set.mem_iInter.mp ha⟩

end GeneralizedKServer.UpperBound.FiniteActionCompactness

module

public import UpperBound.NearestAnchor

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Lipschitz extension from finitely many labelled locations -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.NearestAnchor
universe u v w
variable {T : Type u} [PseudoMetricSpace T] [IsUltrametricDist T]
variable {Y : Type v} [MetricSpace Y] {Λ : Type w} [Fintype Λ]

/-- Repeated locations cause no ambiguity: their assigned values agree. -/
theorem extend_labels (base : Y) (loc : Λ → T) (f : Λ → Y) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, dist (f a) (f b) ≤ L * dist (loc a) (loc b)) :
    ∃ g : T → Y, (∀ a b, dist (g a) (g b) ≤ L * dist a b) ∧ ∀ a, g (loc a) = f a := by
  let S : Finset T := Finset.univ.image loc
  by_cases hS : S.Nonempty
  · have preimage (a : S) : ∃ b : Λ, loc b = a := by
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp a.property
      exact ⟨b, hb⟩
    let pick : S → Λ := fun a => (preimage a).choose
    have hp (a : S) : loc (pick a) = a := (preimage a).choose_spec
    obtain ⟨g, hg, hgl, _⟩ := exists_extension S hS (fun a => f (pick a)) hL
      (fun a b => by simpa only [hp] using! hf (pick a) (pick b))
    refine ⟨g, hgl, ?_⟩
    intro a
    let anchor : S := ⟨loc a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    have he : f (pick anchor) = f a := dist_le_zero.mp (by
      simpa only [hp, anchor, dist_self, mul_zero] using! hf (pick anchor) a)
    exact (hg anchor).trans he
  · have hnone (a : Λ) : False := hS ⟨loc a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    exact ⟨fun _ => base, fun _ _ => by simpa using! mul_nonneg hL dist_nonneg,
      fun a => (hnone a).elim⟩

end GeneralizedKServer.UpperBound.NearestAnchor

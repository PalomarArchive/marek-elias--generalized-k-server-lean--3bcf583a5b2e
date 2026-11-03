module

public import UpperBound.Hierarchy

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Exact dynamic programming semantics (RF5)

Requests are labelled by source points, which may be at pseudodistance zero.
The two finsets distinguish the whole domain from the labels still constrained.
In particular deleting requests does not delete unconstrained domain points.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u v
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T]

abbrev Extended (X : Fin k → Type u) := fun i => X i ⊕ ℕ
abbrev BallAlphabet (X : Fin k → Type u) [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
    (r : ℝ) (hr : 0 ≤ r) := fun i => Balls.Alphabet (X i) r hr

def ExtendedServes (x : Config (Extended X)) (R : Cross X) : Prop :=
  ∃ p ∈ R, x p.1 = Sum.inl p.2

def Realizes (req : T → Cross X) (S J : Finset T) (r : ℝ) (hr : 0 ≤ r)
    (z : Config (BallAlphabet X r hr)) : Prop :=
  ∃ f : T → Config (Extended X),
    (∀ a ∈ S, ∀ i, Balls.mk r hr (f a i) = z i) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ i, Balls.Related (dist a b) (f a i) (f b i)) ∧
    (∀ a ∈ J, ExtendedServes (f a) (req a))

namespace Realizes

theorem empty (req : T → Cross X) (S : Finset T) (r : ℝ) (hr : 0 ≤ r)
    (z : Config (BallAlphabet X r hr)) : Realizes req S ∅ r hr z := by
  choose x hx using fun i => Balls.mk_surjective r hr (z i)
  exact ⟨fun _ => x, fun _ _ i => hx i,
    fun _ _ _ _ i => Balls.related_refl dist_nonneg (x i), by simp⟩

theorem restrict_requests {req : T → Cross X} {S J K : Finset T} {r : ℝ} {hr : 0 ≤ r}
    {z : Config (BallAlphabet X r hr)} (h : Realizes req S J r hr z) (hK : K ⊆ J) :
    Realizes req S K r hr z := by
  obtain ⟨f, hf, hl, hs⟩ := h
  exact ⟨f, hf, hl, fun a ha => hs a (hK ha)⟩

theorem project_iff (req : T → Cross X) (S J : Finset T) (hS : S.Nonempty)
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hle : r ≤ R)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ r) (z : Config (BallAlphabet X R hR)) :
    Realizes req S J R hR z ↔ ∃ y : Config (BallAlphabet X r hr),
      Realizes req S J r hr y ∧ (fun i => Balls.project hr hR hle (y i)) = z := by
  constructor
  · rintro ⟨f, hf, hl, hs⟩
    obtain ⟨a, ha⟩ := hS
    refine ⟨fun i => Balls.mk r hr (f a i), ⟨f, ?_, hl, hs⟩, ?_⟩
    · intro b hb i
      exact Balls.mk_eq.mpr (Balls.related_mono (hdiam b hb a ha) (hl b hb a ha i))
    · funext i
      exact hf a ha i
  · rintro ⟨y, ⟨f, hf, hl, hs⟩, rfl⟩
    refine ⟨f, ?_, hl, hs⟩
    intro a ha i
    exact congrArg (Balls.project hr hR hle) (hf a ha i)

theorem split_iff (req : T → Cross X) {L R JL JR : Finset T} (hdis : Disjoint L R)
    (hjL : JL ⊆ L) (hjR : JR ⊆ R) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a ∈ L, ∀ b ∈ R, dist a b = r) (z : Config (BallAlphabet X r hr)) :
    Realizes req (L ∪ R) (JL ∪ JR) r hr z ↔
      Realizes req L JL r hr z ∧ Realizes req R JR r hr z := by
  constructor
  · rintro ⟨f, hf, hl, hs⟩
    exact ⟨⟨f, fun a ha => hf a (Finset.mem_union_left _ ha),
      fun a ha b hb => hl a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb),
      fun a ha => hs a (Finset.mem_union_left _ ha)⟩,
      ⟨f, fun a ha => hf a (Finset.mem_union_right _ ha),
      fun a ha b hb => hl a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb),
      fun a ha => hs a (Finset.mem_union_right _ ha)⟩⟩
  · rintro ⟨⟨f, hf, hfl, hfs⟩, ⟨g, hg, hgl, hgs⟩⟩
    let h : T → Config (Extended X) := fun a => if a ∈ L then f a else g a
    have hright {a : T} (ha : a ∈ R) : a ∉ L := fun haL => Finset.disjoint_left.mp hdis haL ha
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a ha i
      rcases Finset.mem_union.mp ha with ha | ha
      · simpa [h, ha] using! hf a ha i
      · simpa [h, hright ha] using! hg a ha i
    · intro a ha b hb i
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · simpa [h, ha, hb] using! hfl a ha b hb i
      · simp only [h, if_pos ha, if_neg (hright hb)]
        rw [hc a ha b hb]
        exact Balls.mk_eq.mp ((hf a ha i).trans (hg b hb i).symm)
      · simp only [h, if_neg (hright ha), if_pos hb]
        rw [dist_comm a b, hc b hb a ha]
        exact Balls.mk_eq.mp ((hg a ha i).trans (hf b hb i).symm)
      · simpa [h, hright ha, hright hb] using! hgl a ha b hb i
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · simpa [h, hjL ha] using! hfs a ha
      · simpa [h, hright (hjR ha)] using! hgs a ha

def requestCross (R : Cross X) : Cross (BallAlphabet X 0 (le_refl 0)) :=
  R.image (fun p => ⟨p.1, Balls.mk 0 (le_refl 0) (Sum.inl p.2)⟩)

theorem singleton_iff (req : T → Cross X) (a : T)
    (z : Config (BallAlphabet X 0 (le_refl 0))) :
    Realizes req {a} {a} 0 (le_refl 0) z ↔ Serves z (requestCross (req a)) := by
  constructor
  · rintro ⟨f, hf, hl, hs⟩
    obtain ⟨p, hp, hfp⟩ := hs a (Finset.mem_singleton_self a)
    refine ⟨⟨p.1, Balls.mk 0 (le_refl 0) (Sum.inl p.2)⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [← hf a (Finset.mem_singleton_self a) p.1, hfp]
  · rintro ⟨p, hp, hzp⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    choose x hx using fun i => Balls.mk_surjective 0 (le_refl 0) (z i)
    refine ⟨fun _ => x, fun _ _ i => hx i,
      fun _ _ _ _ i => Balls.related_refl dist_nonneg (x i), ?_⟩
    intro b hb
    have hba : b = a := Finset.mem_singleton.mp hb
    subst b
    refine ⟨q, hq, ?_⟩
    exact Balls.related_zero.mp (Balls.mk_eq.mp ((hx q.1).trans hzp))

end Realizes
end GeneralizedKServer.UpperBound

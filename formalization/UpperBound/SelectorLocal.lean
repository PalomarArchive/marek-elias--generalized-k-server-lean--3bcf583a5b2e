module

public import UpperBound.SelectorGluing

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v

theorem FiniteLaw.mass_or_le {A : Type*} [Fintype A] (μ : FiniteLaw A) (P Q : A → Prop) :
    μ.mass (fun x => P x ∨ Q x) ≤ μ.mass P + μ.mass Q := by
  unfold FiniteLaw.mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, μ.nonneg]

namespace SelectorGluing
variable {T : Type u} [Fintype T] [PseudoMetricSpace T] [IsUltrametricDist T]
variable {k : ℕ} {X : Fin k → Type v} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

theorem exists_success (req : T → Cross X) (μ : T → FiniteLaw (Config X)) (ε δ : ℝ)
    (hT : (Finset.univ : Finset T).Nonempty)
    (hservice : ∀ a, 1 - ε ≤ (μ a).mass (fun x => Serves x (req a)))
    (edge : ∀ (S : Finset T) (hS : S.Nonempty) (a b : T), a ∈ S → b ∈ S →
      ∃ G : Coupling (μ a) (μ b),
        G.joint.mass (fun xy => ¬ EdgeGood req (Hierarchy.radius S hS) xy.1 xy.2) ≤ δ)
    (hsmall : (Fintype.card T : ℝ) * ε + (Fintype.card T - 1 : ℝ) * δ < 1) :
    ∃ z : T → Config X, (∀ a, Serves (z a) (req a)) ∧
      ∀ a b i (p q : X i), Sigma.mk i p ∈ req a → Sigma.mk i q ∈ req b →
        z a i = p → z b i = q → dist p q ≤ 2 * dist a b := by
  obtain ⟨r, _, π, hm, hb⟩ := exists_good_law req μ δ edge Finset.univ hT
  let bad : (T → Config X) → Prop := fun z => ∃ a, ¬ Serves (z a) (req a)
  have hfail (a : T) : π.mass (fun z => ¬ Serves (z a) (req a)) ≤ ε := by
    have he := congrArg (fun law => law.mass (fun x => ¬ Serves x (req a))) (hm a (Finset.mem_univ a))
    rw [FiniteLaw.mass_map] at he
    rw [he, FiniteLaw.mass_compl]
    linarith [hservice a]
  have hf : π.mass bad ≤ (Fintype.card T : ℝ) * ε :=
    (π.mass_union_le (fun a z => ¬ Serves (z a) (req a))).trans (by
      simpa using! Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset T)) => hfail a))
  have hu := π.mass_or_le (fun z => ¬ Good req Finset.univ hT r z) bad
  have hbad : π.mass (fun z => ¬ (Good req Finset.univ hT r z ∧ ∀ a, Serves (z a) (req a))) < 1 := by
    have he : (fun z => ¬ (Good req Finset.univ hT r z ∧ ∀ a, Serves (z a) (req a))) =
        (fun z => ¬ Good req Finset.univ hT r z ∨ bad z) := by funext z; simp only [not_and_or, not_forall, bad]
    rw [he]
    simp only [Finset.card_univ] at hb
    linarith
  rw [FiniteLaw.mass_compl] at hbad
  obtain ⟨z, hz, _⟩ := π.exists_of_mass_pos _ (by linarith : 0 < π.mass
    (fun z => Good req Finset.univ hT r z ∧ ∀ a, Serves (z a) (req a)))
  exact ⟨z, hz.2, fun a b => hz.1.2 a (Finset.mem_univ a) b (Finset.mem_univ b)⟩

omit [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)] in
/-- Only one served literal per label is assigned before extending. -/
theorem extend_success (base : Config X) (req : T → Cross X) (z : T → Config X)
    (hs : ∀ a, Serves (z a) (req a))
    (hp : ∀ a b i (p q : X i), Sigma.mk i p ∈ req a → Sigma.mk i q ∈ req b →
      z a i = p → z b i = q → dist p q ≤ 2 * dist a b) :
    ∃ g : T → Config X, (∀ a b i, dist (g a i) (g b i) ≤ 2 * dist a b) ∧
      ∀ a, Serves (g a) (req a) := by
  have hc (a : T) : ∃ i : Fin k, Sigma.mk i (z a i) ∈ req a := by
    obtain ⟨⟨i, p⟩, hi, he⟩ := hs a
    exact ⟨i, he.symm ▸ hi⟩
  choose coord hm using hc
  have hg (i : Fin k) : ∃ g : T → X i,
      (∀ a b, dist (g a) (g b) ≤ 2 * dist a b) ∧
      ∀ a : {a : T // coord a = i}, g a = z a i := by
    apply NearestAnchor.extend_labels (base i) (fun a : {a : T // coord a = i} => a.val)
      (fun a => z a i) (by norm_num)
    intro a b
    apply hp a b i (z a i) (z b i) _ _ rfl rfl
    · exact (congrArg (fun j => Sigma.mk j (z a j) ∈ req a) a.property).mp (hm a)
    · exact (congrArg (fun j => Sigma.mk j (z b j) ∈ req b) b.property).mp (hm b)
  choose g hgl hge using hg
  refine ⟨fun a i => g i a, fun a b i => hgl i a b, ?_⟩
  intro a
  refine ⟨Sigma.mk (coord a) (z a (coord a)), hm a, ?_⟩
  exact hge (coord a) ⟨a, rfl⟩

end SelectorGluing
end GeneralizedKServer.UpperBound

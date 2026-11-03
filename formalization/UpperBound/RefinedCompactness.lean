module

public import UpperBound.StandardRestriction
public import UpperBound.RefinedTowerFinite
public import UpperBound.FiniteActionCompactness
public import UpperBound.ActionPolicy

/-! # The refined bound on arbitrary coordinate metric spaces

One finite restriction handles a whole finite family of words and all shared
prefixes. The original offline benchmark is preserved exactly. The compactness
argument concerns a finite action alphabet, not compactness of the metric spaces.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace GeneralizedKServer.UpperBound
universe u

/-- A finite-space input with the actual partial-standard trace semantics. -/
def StandardFiniteTarget (k : ℕ) (c : ℝ) : Prop :=
  ∀ (X : Fin k → Type u) [∀ i, MetricSpace (X i)] [∀ i, Finite (X i)] (s : Config X),
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ, algCost A σ ≤ c * P.cost s

namespace StandardArbitrary
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

theorem finite_family (c : ℝ) (hfinite : StandardFiniteTarget.{u} k c)
    (s : Config X) (words : Finset (List (Request X k)))
    (hstd : ∀ σ ∈ words, StandardHistory σ) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ ∈ words, algCost A σ ≤ c * optCost s σ := by
  let S := FiniteRestriction.spaces s words
  let s' := FiniteRestriction.start s words
  obtain ⟨B, _, hB⟩ := hfinite (Restricted.Space S) s'
  let A : OnlineAlg s k := Restricted.extend S B
  refine ⟨lazify A, lazify_isLazy A, ?_⟩
  intro σ hσ
  obtain ⟨τ, hτ⟩ := FiniteRestriction.word_preimage s words σ hσ
  have ht : StandardHistory τ := (Restricted.liftWord_standard_iff S τ).mp (hτ ▸ hstd σ hσ)
  apply (lazify_cost_le A σ).trans
  rw [← hτ]
  change algCost (Restricted.extend S B) (Restricted.liftWord S τ) ≤ c * optCost s (Restricted.liftWord S τ)
  rw [Restricted.extend_cost]
  have he : optCost s (Restricted.liftWord S τ) = optCost s' τ := Restricted.optimum_eq S s' τ
  rw [he]
  let (i : Fin k) : Fintype (Restricted.Space S i) := Fintype.ofFinite _
  obtain ⟨P, hP⟩ := optCost_attained s' τ
  simpa only [hP] using hB τ ht P

theorem exists_assignment (hk : 0 < k) (c : ℝ) (hfinite : StandardFiniteTarget.{u} k c)
    (s : Config X) :
    ∃ a : List (Request X k) → Fin k, ∀ σ, StandardHistory σ →
      algCost (ActionPolicy.algorithm s a) σ ≤ c * optCost s σ := by
  classical
  let I := {σ : List (Request X k) // StandardHistory σ}
  let Q (σ : I) (a : List (Request X k) → Fin k) : Prop :=
    algCost (ActionPolicy.algorithm s a) σ.val ≤ c * optCost s σ.val
  have hl (σ : I) : ∃ S : Finset (List (Request X k)), ∀ a b : List (Request X k) → Fin k,
      (∀ h ∈ S, a h = b h) → (Q σ a ↔ Q σ b) := by
    refine ⟨ActionPolicy.coordinates σ.val, ?_⟩
    intro a b hab
    dsimp [Q]
    rw [ActionPolicy.cost_congr s a b σ.val hab]
  have hf (S : Finset I) : ∃ a : List (Request X k) → Fin k, ∀ σ ∈ S, Q σ a := by
    let words := S.image Subtype.val
    have hstd : ∀ σ ∈ words, StandardHistory σ := by
      intro σ hσ
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hσ
      exact τ.property
    obtain ⟨A, hlazy, hA⟩ := finite_family c hfinite s words hstd
    refine ⟨ActionPolicy.encode hk A hlazy, ?_⟩
    intro σ hσ
    change algCost (ActionPolicy.algorithm s _) σ.val ≤ _
    rw [ActionPolicy.cost_encode]
    exact hA σ.val (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)
  obtain ⟨a, ha⟩ := FiniteActionCompactness.exists_assignment Q hl hf
  exact ⟨a, fun σ hσ => ha ⟨σ, hσ⟩⟩

end StandardArbitrary

/-- The finite-to-arbitrary extension retains the request class and exact costs. -/
theorem standard_finite_to_arbitrary {k : ℕ} (hk : 0 < k) (c : ℝ) (hc : 0 ≤ c)
    (hfinite : StandardFiniteTarget.{u} k c)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ, algCost A σ ≤ c * P.cost s := by
  obtain ⟨a, ha⟩ := StandardArbitrary.exists_assignment hk c hfinite s
  refine ⟨ActionPolicy.algorithm s a, ActionPolicy.algorithm_lazy s a, ?_⟩
  intro σ hσ P
  exact (ha σ hσ).trans (mul_le_mul_of_nonneg_left (optCost_le_trace s P) hc)

theorem refined_arbitrary {k : ℕ} (hk : 0 < k)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ, algCost A σ ≤ (RefinedParameters.fnew k : ℝ) * P.cost s :=
  standard_finite_to_arbitrary hk _ (Nat.cast_nonneg _) (fun _ _ _ s => refined_finite hk s) s

theorem refined_tower_arbitrary {k : ℕ} (hk : 2 ≤ k)
    {X : Fin k → Type u} [∀ i, MetricSpace (X i)] (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ σ : List (Request X k), StandardHistory σ →
      ∀ P : Trace σ, algCost A σ ≤ (TowerLowerBound.tower (k + 4) : ℝ) * P.cost s := by
  obtain ⟨A, hlazy, hA⟩ := refined_arbitrary (by omega : 0 < k) s
  refine ⟨A, hlazy, fun σ hσ P => (hA σ hσ P).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (P.cost_nonneg s)
  exact_mod_cast RefinedParameters.factor_le_tower hk

end GeneralizedKServer.UpperBound

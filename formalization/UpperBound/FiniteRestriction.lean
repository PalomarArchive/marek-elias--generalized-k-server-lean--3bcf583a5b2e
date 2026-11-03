module

public import UpperBound.RestrictedPolicies

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite coordinate supports and attained unrestricted offline optima

One finite support is chosen for an entire finite collection of request words.
The same restriction therefore works for every shared prefix in that collection.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.FiniteRestriction
universe u
variable {k D : ℕ} {X : Fin k → Type u}

def wordPoints (σ : List (Request X D)) : Finset (Sigma X) := by
  classical
  exact σ.toFinset.biUnion Request.options

def points (s : Config X) (words : Finset (List (Request X D))) : Finset (Sigma X) := by
  classical
  exact (Finset.univ.image (fun i => Sigma.mk i (s i))) ∪ words.biUnion wordPoints

def spaces (s : Config X) (words : Finset (List (Request X D))) (i : Fin k) : Set (X i) :=
  {x | Sigma.mk i x ∈ points s words}

instance finite_space (s : Config X) (words : Finset (List (Request X D))) (i : Fin k) :
    Finite (Restricted.Space (spaces s words) i) := by
  classical
  let f : Restricted.Space (spaces s words) i → points s words := fun x => ⟨⟨i, x.val⟩, x.property⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  simpa only [f, Sigma.mk.inj_iff, heq_eq_eq, true_and] using! he

theorem start_supported (s : Config X) (words : Finset (List (Request X D))) :
    Restricted.SupportedConfig (spaces s words) s := by
  classical
  intro i
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

def start (s : Config X) (words : Finset (List (Request X D))) : Config (Restricted.Space (spaces s words)) :=
  fun i => ⟨s i, start_supported s words i⟩

theorem word_supported (s : Config X) (words : Finset (List (Request X D))) (σ : List (Request X D))
    (hσ : σ ∈ words) : ∀ r ∈ σ, Restricted.SupportedRequest (spaces s words) r := by
  classical
  intro r hr p hp
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨σ, hσ,
    Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, hp⟩⟩))

theorem word_preimage (s : Config X) (words : Finset (List (Request X D))) (σ : List (Request X D))
    (hσ : σ ∈ words) : ∃ τ : List (Request (Restricted.Space (spaces s words)) D), Restricted.liftWord (spaces s words) τ = σ :=
  Restricted.word_preimage _ σ (word_supported s words σ hσ)

variable [∀ i, MetricSpace (X i)]

/-- Restriction to the finite offered points proves attainment without any
compactness assumption on the original coordinate spaces. -/
theorem optimum_attained (s : Config X) (σ : List (Request X D)) : ∃ P : Trace σ, optCost s σ = P.cost s := by
  classical
  let words : Finset (List (Request X D)) := {σ}
  let S := spaces s words
  obtain ⟨τ, hτ⟩ := word_preimage s words σ (Finset.mem_singleton_self _)
  obtain ⟨Q, hQ⟩ := optCost_attained (start s words) τ
  let P : Trace σ := {
    path := (Restricted.liftTrace S Q).path
    legal := by rw [← hτ]; exact (Restricted.liftTrace S Q).legal }
  refine ⟨P, ?_⟩
  calc
    optCost s σ = optCost (start s words) τ := by rw [← hτ]; exact Restricted.optimum_eq S (start s words) τ
    _ = Q.cost (start s words) := hQ
    _ = P.cost s := (Restricted.liftTrace_cost S Q (start s words)).symm

theorem lazy_optimum_attained (s : Config X) (σ : List (Request X D)) :
    ∃ P : Trace σ, IsLazyPath s P.path σ ∧ optCost s σ = P.cost s := by
  obtain ⟨P, hP⟩ := optimum_attained s σ
  obtain ⟨Q, hQ, hc⟩ := offline_lazification P s
  exact ⟨Q, hQ, le_antisymm (optCost_le_trace s Q) (by rw [hP]; exact hc)⟩

end GeneralizedKServer.UpperBound.FiniteRestriction

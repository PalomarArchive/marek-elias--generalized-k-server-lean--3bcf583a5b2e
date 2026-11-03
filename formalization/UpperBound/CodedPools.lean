module

public import UpperBound.MovingPoolCertificate
public import UpperBound.PoolEncoding

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Full joint posterior and request service after observation-measurable coding -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem conditionalLaw_congr_on {Ω O S : Type*} [Fintype Ω] [Fintype O] [Fintype S]
    (p : FiniteLaw Ω) (obs : Ω → O) (o : O) (ho : p.map obs o ≠ 0)
    (Z Z' : Ω → S) (h : ∀ ω, obs ω = o → Z ω = Z' ω) :
    p.conditionalLaw obs o Z = p.conditionalLaw obs o Z' := by
  apply FiniteLaw.ext
  intro z
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : obs ω = o
  · rw [h ω hω]
  · simp [fiber_zero_off p obs o ho ω hω]

end FiniteLaw
namespace MovingPools
universe u v w u'
variable {k D P N : ℕ} [NeZero P] {X : Fin k → Type u} {T : Fin k → Type u'}
variable [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]

def encodeConfig (E : ∀ i, X i → T i) (z : Config X) : Config T := fun i => E i (z i)
def encodeLiteral (E : ∀ i, X i → T i) (p : Sigma X) : Sigma T := ⟨p.1, E p.1 p.2⟩
def codedCross (A : Pool X P) (E : ∀ i, X i → T i) (R : Cross X) : Cross T :=
  (retained A R).image (encodeLiteral E)
def codedLaw (A : Pool X P) (E : ∀ i, X i → T i) (μ : JointLaw X) : JointLaw T :=
  (projectedLaw A μ).map (encodeConfig E)

omit [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)] in
theorem codedCross_card (A : Pool X P) (E : ∀ i, X i → T i) (R : Cross X) :
    (codedCross A E R).card ≤ R.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

omit [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)] in
theorem serves_encode (A : Pool X P) (E : ∀ i, X i → T i) (R : Cross X) (z : Config X)
    (hz : Serves z (retained A R)) : Serves (encodeConfig E z) (codedCross A E R) := by
  obtain ⟨p, hp, hz⟩ := hz
  exact ⟨encodeLiteral E p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, congrArg (E p.1) hz⟩

omit [NeZero P] [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)] in
theorem serves_decode (A : Pool X P) (E : ∀ i, X i → T i) (dec : ∀ i, T i → X i)
    (hdec : ∀ i j, dec i (E i (A i j)) = A i j) (R : Cross X) (p : Config T)
    (hp : Serves p (codedCross A E R)) : Serves (fun i => dec i (p i)) R := by
  obtain ⟨q, hq, hp⟩ := hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hr, j, hj⟩ := Finset.mem_filter.mp hr
  refine ⟨r, hr, ?_⟩
  change dec r.1 (p r.1) = r.2
  change p r.1 = E r.1 r.2 at hp
  rw [hp, ← hj, hdec]

theorem coded_service (A : Pool X P) (E : ∀ i, X i → T i) (μ : JointLaw X)
    (r : Request X D) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcover : ∀ i y, θ ≤ (μ.map (fun x => x i)) y → ∃ j, A i j = y)
    (hs : μ.mass (fun x => Serves x r.options) = 1) :
    1 - D * θ ≤ (codedLaw A E μ).mass (fun z => Serves z (codedCross A E r.options)) := by
  change _ ≤ ((projectedLaw A μ).map _).mass _
  rw [FiniteLaw.mass_map]
  exact (projected_service A μ r hθ hcover hs).trans
    ((projectedLaw A μ).mass_mono (fun z hz => serves_encode A E r.options z hz))

def codedRequest (A : Pool X P) (E : ∀ i, X i → T i) (μ : JointLaw X)
    (r : Request X D) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcover : ∀ i y, θ ≤ (μ.map (fun x => x i)) y → ∃ j, A i j = y)
    (hs : μ.mass (fun x => Serves x r.options) = 1) (hsmall : (D : ℝ) * θ < 1) : Request T D where
  options := codedCross A E r.options
  nonempty := (retained_nonempty A μ r hθ hcover hs hsmall).image _
  card_le := (codedCross_card A E r.options).trans r.card_le

variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

def codedAtTime (obs : Fin (N + 1) → Ω → O) (E : Fin (N + 1) → O → ∀ i, X i → T i)
    (t : Fin (N + 1)) (s : Ω × Paths X N) : Config T := encodeConfig (E t (obs t s.1)) (atTime s.2 t)

theorem extendedLaw_coded_posterior (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X)
    (E : Fin (N + 1) → O → ∀ i, X i → T i) (t : Fin (N + 1)) (o : O)
    (ho : P₀.map (obs t) o ≠ 0) :
    (extendedLaw P₀ obs A Y).conditionalLaw (obs t ∘ Prod.fst) o (codedAtTime obs E t) =
      codedLaw (A t o) (E t o) (P₀.conditionalLaw (obs t) o (Y t)) := by
  have ho' : (extendedLaw P₀ obs A Y).map (obs t ∘ Prod.fst) o ≠ 0 := by
    rw [extendedLaw_observation]; exact ho
  rw [FiniteLaw.conditionalLaw_congr_on _ _ _ ho' (codedAtTime obs E t)
    (encodeConfig (E t o) ∘ (fun s => atTime s.2 t)) (by
      intro s hs
      change obs t s.1 = o at hs
      simp only [codedAtTime, hs, Function.comp_apply])]
  rw [FiniteLaw.conditionalLaw_map, extendedLaw_posterior P₀ obs A Y t o ho]
  rfl

theorem extendedLaw_coded_service (P₀ : FiniteLaw Ω) (obs : Fin (N + 1) → Ω → O)
    (A : Fin (N + 1) → O → Pool X P) (Y : Fin (N + 1) → Ω → Config X)
    (E : Fin (N + 1) → O → ∀ i, X i → T i) (t : Fin (N + 1)) (o : O)
    (ho : P₀.map (obs t) o ≠ 0) (r : Request X D) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcover : ∀ i y, θ ≤ ((P₀.conditionalLaw (obs t) o (Y t)).map (fun x => x i)) y →
      ∃ j, A t o i j = y)
    (hs : (P₀.conditionalLaw (obs t) o (Y t)).mass (fun x => Serves x r.options) = 1) :
    1 - D * θ ≤ ((extendedLaw P₀ obs A Y).conditionalLaw (obs t ∘ Prod.fst) o
      (codedAtTime obs E t)).mass (fun z => Serves z (codedCross (A t o) (E t o) r.options)) := by
  rw [extendedLaw_coded_posterior P₀ obs A Y E t o ho]
  exact coded_service _ _ _ _ hθ hcover hs

end MovingPools
end GeneralizedKServer.UpperBound

module

public import UpperBound.QuantizedPools

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One finite radial product chosen before any requests arrive -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.QuantizedPools
variable {P : ℕ} {X : Type*} [MetricSpace X] [Fintype X]

def symbolCatalogue (X : Type*) [MetricSpace X] [Fintype X] : Finset Radial :=
  (catalogue X).attach.image (fun r => ⟨⟨r.val, catalogue_nonneg r.property⟩⟩)

theorem mem_symbolCatalogue (r : Radial) : r ∈ symbolCatalogue X ↔ (r.cost : ℝ) ∈ catalogue X := by
  constructor
  · intro h
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp h
    have hv := congrArg (fun a : Radial => (a.cost : ℝ)) he
    change (s.val : ℝ) = (r.cost : ℝ) at hv
    rw [← hv]
    exact s.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨r.cost, h⟩, Finset.mem_attach _ _, Radial.ext rfl⟩

abbrev Target (X : Type*) [MetricSpace X] [Fintype X] (P : ℕ) := Fin (P - 1) → ↥(symbolCatalogue X)

def zeroTarget : Target X P := fun _ => ⟨0, (mem_symbolCatalogue 0).mpr zero_mem_catalogue⟩

def code (A : ℕ → Fin P → X) (n : ℕ) (x : Fin P) : Target X P := fun j =>
  ⟨NameCode.code (hierarchy A n) x j, by
    apply (mem_symbolCatalogue _).mpr
    unfold NameCode.code
    split
    · change NameCode.radius (hierarchy A n) j ∈ catalogue X
      obtain ⟨ℓ, _, he⟩ := NameCode.radius_attained (hierarchy A n) j
      rw [he]
      exact hierarchy_mem_catalogue A n _ _
    · exact zero_mem_catalogue⟩

theorem code_distance (A : ℕ → Fin P → X) (n : ℕ) (x y : Fin P) :
    dist (code A n x) (code A n y) = hierarchy A n x y := by
  have he : dist (code A n x) (code A n y) =
      dist (NameCode.code (hierarchy A n) x) (NameCode.code (hierarchy A n) y) := by
    apply le_antisymm
    · apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact dist_le_pi_dist (NameCode.code (hierarchy A n) x) (NameCode.code (hierarchy A n) y) j
    · apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact dist_le_pi_dist (code A n x) (code A n y) j
  exact he.trans (NameCode.isometry _ _ _)

theorem code_stability (A : ℕ → Fin P → X) (n m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (h : SingleLinkage.AgreementAbove (entry A n) (entry A m) R) (x : Fin P) :
    dist (code A n x) (code A m x) ≤ R := by
  have hh := SingleLinkage.linkage_agreement (entry_comm A n) (entry_comm A m) hR h
  have hc := NameCode.stability (hierarchy A n) (hierarchy A m) hR hh x
  apply (dist_pi_le_iff hR).mpr
  intro j
  exact (dist_pi_le_iff hR).mp hc j

theorem code_initial (A : ℕ → Fin P → X) (x : Fin P) : code A 0 x = zeroTarget := by
  funext j
  apply Subtype.ext
  change NameCode.code (hierarchy A 0) x j = 0
  have hr : NameCode.radius (hierarchy A 0) j = 0 := by
    apply le_antisymm _ (NameCode.radius_nonneg _ _)
    obtain ⟨ℓ, hℓ⟩ := NameCode.lower_nonempty j
    have h := NameCode.radius_le (hierarchy A 0) j ℓ (Finset.mem_Iio.mp hℓ)
    have hz := SingleLinkage.le_entry (entry A 0) (entry_nonneg A 0) (NameCode.index j) ℓ
    simp only [entry_zero] at hz
    exact h.trans hz
  simp [NameCode.code, NameCode.active, hr]

theorem code_causal (A B : ℕ → Fin P → X) (n : ℕ) (h : ∀ t, t ≤ n → A t = B t) (x : Fin P) :
    code A n x = code B n x := by
  have he : entry A n = entry B n := by
    funext i j
    apply congrArg DistanceQuantizer.State.value
    apply DistanceQuantizer.run_causal
    intro t ht
    rw [h t ht]
  have hu : hierarchy A n = hierarchy B n := by
    unfold hierarchy
    congr 1
  funext j
  apply Subtype.ext
  exact congrArg (fun u => NameCode.code u x j) hu

end GeneralizedKServer.UpperBound.QuantizedPools

module

public import UpperBound.FixedSelector
public import UpperBound.RefinedFiniteness

/-! # Fixed selector restricted to partial-standard crosses and initialization pins -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Moments
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

theorem exists_standard_selector (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (hD : 0 < D)
    (base : Config X) (ε Γ : ℝ) (hε : 0 ≤ ε) (hΓ : CategoryBound k D Γ (SupportRecurrence.F k))
    (hsmall : (SupportRecurrence.F k : ℝ) * ε + (2 * SupportRecurrence.F k - 2 : ℝ) * Reference.eta m * Γ < 1) :
    ∃ A : Profile S m → Config X,
      (∀ v w i, dist (A v i) (A w i) ≤ 2 * distance S v w) ∧
      (∀ v R, PartialStandard R → Justified (D := D) S ε v R → Serves (A v) R) ∧
      ∀ x, A (diracProfile S m x) = x := by
  let Λ := {p : Profile S m × Cross X // Justified (D := D) S ε p.1 p.2 ∧ PartialStandard p.2}
  let loc : Λ → Profile S m := fun a => a.val.1
  let req : Λ → Cross X := fun a => a.val.2
  have hwidth (a : Λ) : (req a).card ≤ D := a.property.1.1
  have hl (J : Finset Λ) (hJ : J.card ≤ SupportRecurrence.F k) :
      ∃ A : Profile S m → Config X,
        (∀ v w i, dist (A v i) (A w i) ≤ 2 * distance S v w) ∧
        ∀ a ∈ J, Serves (A (loc a)) (req a) := by
    have hm' (a : J) := a.val.property.1.2
    choose μ hμ hs using hm'
    obtain ⟨g, hg, hgs⟩ := local_selection S hm base (fun a : J => loc a) (fun a => req a)
      (fun a => hwidth a) (by simpa using! hJ) μ hμ ε Γ hε hΓ hs hsmall
    exact ⟨g, hg, fun a ha => hgs ⟨a, ha⟩⟩
  let : MetricSpace (Profile S m) := profileMetric S m
  let : IsUltrametricDist (Profile S m) := profile_ultrametric S m
  let : MetricSpace (Profile S m) := scaledMetric (Profile S m) 2 (by norm_num)
  let : IsUltrametricDist (Profile S m) := ⟨fun v w z => by
    change 2 * distance S v z ≤ max (2 * distance S v w) (2 * distance S w z)
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (WeightedProfiles.triangle_max (nnWeight S) v w z) (by norm_num)⟩
  obtain ⟨A, hA, hs⟩ := RefinedFiniteness.ultrametric_selection_of_small_subfamilies base loc req (fun a => a.property.2) hl
  have hserve (v : Profile S m) (R : Cross X) (hstd : PartialStandard R) (hR : Justified (D := D) S ε v R) : Serves (A v) R :=
    hs ⟨⟨v, R⟩, hR, hstd⟩ (Finset.mem_univ _)
  refine ⟨A, hA, hserve, ?_⟩
  intro x
  funext i
  have hj : Justified (D := D) S ε (diracProfile S m x) {Sigma.mk i (x i)} := by
    refine ⟨by simpa using! hD, FiniteLaw.pure x, dirac_compatible S hm x, ?_⟩
    have he : (FiniteLaw.pure x).mass (fun y => Serves y {Sigma.mk i (x i)}) = 1 := by
      rw [FiniteLaw.mass_eq_expect, FiniteLaw.expect_pure]
      simp [Serves]
    rw [he]
    linarith
  obtain ⟨p, hp, he⟩ := hserve _ _ (PartialStandard.singleton _) hj
  have hp' : p = Sigma.mk i (x i) := Finset.mem_singleton.mp hp
  subst p
  exact he


structure StandardFixedSelector (S : DyadicScales X) (m D : ℕ) (ε : ℝ)
    extends SelectorMap S m D ε where
  service : ∀ v R, PartialStandard R → Justified (D := D) S ε v R → Serves (toFun v) R

instance {S : DyadicScales X} {m : ℕ} {ε : ℝ} :
    CoeOut (StandardFixedSelector S m D ε) (SelectorMap S m D ε) := ⟨StandardFixedSelector.toSelectorMap⟩

def standardFixedSelector (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (hD : 0 < D)
    (base : Config X) (ε Γ : ℝ) (hε : 0 ≤ ε)
    (hΓ : CategoryBound k D Γ (SupportRecurrence.F k))
    (hsmall : (SupportRecurrence.F k : ℝ) * ε +
      (2 * SupportRecurrence.F k - 2 : ℝ) * Reference.eta m * Γ < 1) :
    StandardFixedSelector S m D ε :=
  let h := exists_standard_selector S hm hD base ε Γ hε hΓ hsmall
  ⟨⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩, h.choose_spec.2.1⟩

end GeneralizedKServer.UpperBound.Moments

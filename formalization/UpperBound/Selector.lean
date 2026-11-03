module

public import UpperBound.ProfileEdges
public import UpperBound.Finiteness
public import UpperBound.Specialization

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # One fixed selector on the entire reference grid (RS3--RS6) -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.Moments
universe u v
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

theorem local_selection {F : ℕ} {T : Type v} [Fintype T]
    (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (base : Config X)
    (loc : T → Profile S m) (req : T → Cross X) (hwidth : ∀ a, (req a).card ≤ D)
    (hcard : Fintype.card T ≤ F)
    (μ : T → FiniteLaw (Config X)) (hμ : ∀ a, Compatible S (μ a) (loc a))
    (ε Γ : ℝ) (hε : 0 ≤ ε) (hΓ : CategoryBound k D Γ F)
    (hservice : ∀ a, 1 - ε ≤ (μ a).mass (fun x => Serves x (req a)))
    (hsmall : (F : ℝ) * ε + (2 * F - 2 : ℝ) * Reference.eta m * Γ < 1) :
    ∃ g : Profile S m → Config X,
      (∀ v w i, dist (g v i) (g w i) ≤ 2 * distance S v w) ∧
      ∀ a, Serves (g (loc a)) (req a) := by
  letI := profileMetric S m
  letI := profile_ultrametric S m
  letI : PseudoMetricSpace T := PseudoMetricSpace.induced loc inferInstance
  letI : IsUltrametricDist T := ⟨fun a b c => dist_triangle_max (loc a) (loc b) (loc c)⟩
  by_cases hT : (Finset.univ : Finset T).Nonempty
  · have edge (V : Finset T) (hV : V.Nonempty) (a b : T) (ha : a ∈ V) (hb : b ∈ V) :
        ∃ G : Coupling (μ a) (μ b),
          G.joint.mass (fun xy => ¬ SelectorGluing.EdgeGood req (Hierarchy.radius V hV) xy.1 xy.2) ≤
            Reference.eta m * Γ := by
      have hr : Hierarchy.radius V hV = 0 ∨ ∃ j : S.Level, Hierarchy.radius V hV = S.radius j := by
        by_cases hz : Hierarchy.radius V hV = 0
        · exact Or.inl hz
        · right
          have hp : 0 < Hierarchy.radius V hV := lt_of_le_of_ne (Hierarchy.radius_nonneg hV) (Ne.symm hz)
          obtain ⟨⟨v, w⟩, _, he⟩ := Finset.exists_mem_eq_sup' (hV.product hV) (fun p : T × T => dist p.1 p.2)
          have hd : distance S (loc v) (loc w) = Hierarchy.radius V hV := he.symm
          obtain ⟨j, hj⟩ := distance_is_scale S (loc v) (loc w) (hd ▸ hp)
          exact ⟨j, hd.symm.trans hj⟩
      exact exists_edge S hm loc req hwidth hcard μ hμ Γ hΓ _ hr a b
        (Hierarchy.dist_le_radius hV ha hb)
    have hn1 : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Finset.card_pos.mpr hT
    have hnF : (Fintype.card T : ℝ) ≤ F := by exact_mod_cast hcard
    have hd : 0 ≤ Reference.eta m * Γ := mul_nonneg (Reference.eta_pos hm).le hΓ.nonneg
    have hlocal : (Fintype.card T : ℝ) * ε + (Fintype.card T - 1 : ℝ) * (Reference.eta m * Γ) < 1 := by
      have h1 := mul_le_mul_of_nonneg_right hnF hε
      have h2 := mul_le_mul_of_nonneg_right (show (Fintype.card T - 1 : ℝ) ≤ 2 * F - 2 by linarith) hd
      nlinarith
    obtain ⟨z, hz, hp⟩ := SelectorGluing.exists_success req μ ε (Reference.eta m * Γ) hT hservice edge hlocal
    obtain ⟨f, hf, hs⟩ := SelectorGluing.extend_success base req z hz hp
    have hg (i : Fin k) : ∃ g : Profile S m → X i,
        (∀ v w, dist (g v) (g w) ≤ 2 * dist v w) ∧ ∀ a, g (loc a) = f a i :=
      NearestAnchor.extend_labels (base i) loc (fun a => f a i) (by norm_num) (fun a b => hf a b i)
    choose g hgl hge using hg
    refine ⟨fun v i => g i v, fun v w i => hgl i v w, ?_⟩
    intro a
    have he : (fun i => g i (loc a)) = f a := funext (fun i => hge i a)
    change Serves (fun i => g i (loc a)) (req a)
    rw [he]
    exact hs a
  · refine ⟨fun _ => base, fun v w i => ?_, fun a => False.elim (hT ⟨a, Finset.mem_univ a⟩)⟩
    simpa using! mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (WeightedProfiles.nonneg (nnWeight S) v w)

def Justified (S : DyadicScales X) {m : ℕ} (ε : ℝ) (v : Profile S m) (R : Cross X) : Prop :=
  R.card ≤ D ∧ ∃ μ : FiniteLaw (Config X), Compatible S μ v ∧ 1 - ε ≤ μ.mass (fun x => Serves x R)

/-- Parameterized selector. The quantified law is any compatible full joint law;
the same map serves all its justified requests and fixes every exact Dirac grid. -/
theorem exists_selector (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (hD : 0 < D)
    (base : Config X) (ε Γ : ℝ) (hε : 0 ≤ ε) (hΓ : CategoryBound k D Γ)
    (hsmall : (Constants.F k D : ℝ) * ε + (2 * Constants.F k D - 2 : ℝ) * Reference.eta m * Γ < 1) :
    ∃ A : Profile S m → Config X,
      (∀ v w i, dist (A v i) (A w i) ≤ 2 * distance S v w) ∧
      (∀ v R, Justified (D := D) S ε v R → Serves (A v) R) ∧
      ∀ x, A (diracProfile S m x) = x := by
  let Λ := {p : Profile S m × Cross X // Justified (D := D) S ε p.1 p.2}
  let loc : Λ → Profile S m := fun a => a.val.1
  let req : Λ → Cross X := fun a => a.val.2
  have hwidth (a : Λ) : (req a).card ≤ D := a.property.1
  have hl (J : Finset Λ) (hJ : J.card ≤ Constants.F k D) :
      ∃ A : Profile S m → Config X,
        (∀ v w i, dist (A v i) (A w i) ≤ 2 * distance S v w) ∧
        ∀ a ∈ J, Serves (A (loc a)) (req a) := by
    have hm' (a : J) := a.val.property.2
    choose μ hμ hs using hm'
    obtain ⟨g, hg, hgs⟩ := local_selection S hm base (fun a : J => loc a) (fun a => req a)
      (fun a => hwidth a) (by simpa using! hJ) μ hμ ε Γ hε hΓ hs hsmall
    exact ⟨g, hg, fun a ha => hgs ⟨a, ha⟩⟩
  letI : MetricSpace (Profile S m) := profileMetric S m
  letI : IsUltrametricDist (Profile S m) := profile_ultrametric S m
  letI : MetricSpace (Profile S m) := scaledMetric (Profile S m) 2 (by norm_num)
  letI : IsUltrametricDist (Profile S m) := ⟨fun v w z => by
    change 2 * distance S v z ≤ max (2 * distance S v w) (2 * distance S w z)
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (WeightedProfiles.triangle_max (nnWeight S) v w z) (by norm_num)⟩
  obtain ⟨A, hA, hs⟩ := ultrametric_selection_of_small_subfamilies base loc req hwidth hl
  have hserve (v : Profile S m) (R : Cross X) (hR : Justified (D := D) S ε v R) : Serves (A v) R :=
    hs ⟨⟨v, R⟩, hR⟩ (Finset.mem_univ _)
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
  obtain ⟨p, hp, he⟩ := hserve _ _ hj
  have hp' : p = Sigma.mk i (x i) := Finset.mem_singleton.mp hp
  subst p
  exact he

end GeneralizedKServer.UpperBound.Moments

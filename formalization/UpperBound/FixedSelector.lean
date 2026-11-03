module

public import UpperBound.Selector

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace GeneralizedKServer.UpperBound.Moments
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

/-- Geometry used by both conversion passes, independent of the service class. -/
structure SelectorMap (S : DyadicScales X) (m D : ℕ) (ε : ℝ) where
  toFun : Profile S m → Config X
  lipschitz : ∀ v w i, dist (toFun v i) (toFun w i) ≤ 2 * distance S v w
  dirac : ∀ x, toFun (diracProfile S m x) = x

instance {S : DyadicScales X} {m : ℕ} {ε : ℝ} :
    CoeFun (SelectorMap S m D ε) (fun _ => Profile S m → Config X) := ⟨SelectorMap.toFun⟩

structure FixedSelector (S : DyadicScales X) (m D : ℕ) (ε : ℝ)
    extends SelectorMap S m D ε where
  service : ∀ v R, Justified (D := D) S ε v R → Serves (toFun v) R

instance {S : DyadicScales X} {m : ℕ} {ε : ℝ} :
    CoeOut (FixedSelector S m D ε) (SelectorMap S m D ε) := ⟨FixedSelector.toSelectorMap⟩

instance {S : DyadicScales X} {m : ℕ} {ε : ℝ} :
    CoeFun (FixedSelector S m D ε) (fun _ => Profile S m → Config X) := ⟨fun A => A.toFun⟩

def fixedSelector (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (hD : 0 < D)
    (base : Config X) (ε Γ : ℝ) (hε : 0 ≤ ε) (hΓ : CategoryBound k D Γ)
    (hsmall : (Constants.F k D : ℝ) * ε + (2 * Constants.F k D - 2 : ℝ) * Reference.eta m * Γ < 1) :
    FixedSelector S m D ε :=
  let h := exists_selector S hm hD base ε Γ hε hΓ hsmall
  ⟨⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩, h.choose_spec.2.1⟩

def baselineEpsilon (k D : ℕ) : ℝ := 1 / (4 * Constants.F k D)

theorem baselineEpsilon_pos (k D : ℕ) : 0 < baselineEpsilon k D := by
  have : (0 : ℝ) < Constants.F k D := by exact_mod_cast Constants.F_pos k D
  unfold baselineEpsilon
  positivity

theorem baseline_small (k D : ℕ) :
    (Constants.F k D : ℝ) * baselineEpsilon k D +
      (2 * Constants.F k D - 2 : ℝ) * Reference.eta (Constants.m k D) * Constants.gamma k D < 1 := by
  have hF : (0 : ℝ) < Constants.F k D := by exact_mod_cast Constants.F_pos k D
  have hΓ : (0 : ℝ) < Constants.gamma k D := by exact_mod_cast Constants.gamma_pos k D
  have he : Reference.eta (Constants.m k D) * (Constants.gamma k D : ℝ) = 1 / (4 * Constants.F k D) := by
    unfold Reference.eta Constants.m
    push_cast
    field_simp
  rw [mul_assoc (2 * (Constants.F k D : ℝ) - 2), he]
  unfold baselineEpsilon
  rw [← add_mul]
  have hd : (0 : ℝ) < 4 * Constants.F k D := by positivity
  rw [mul_one_div, div_lt_iff₀ hd]
  linarith

def baselineSelector (S : DyadicScales X) (hD : 0 < D) (base : Config X) :
    FixedSelector S (Constants.m k D) D (baselineEpsilon k D) :=
  fixedSelector S (Constants.m_pos k D) hD base (baselineEpsilon k D) (Constants.gamma k D)
    (baselineEpsilon_pos k D).le (CategoryBound.baseline k D) (baseline_small k D)

end GeneralizedKServer.UpperBound.Moments

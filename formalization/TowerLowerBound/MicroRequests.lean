module

public import TowerLowerBound.HelperGeometry
public import TowerLowerBound.SetChasing
public import TowerLowerBound.TracePaths

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! A fixed bijection for each pending outer request and the actual micro-request
transition. Helper replies keep the outer state, hence the same bijection. -/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

structure MicroState (d : ℕ) {g m} (G : SetChasingRule g m) where
  label : Label d
  outer : G.State

def blockEquiv {d g m} (G : SetChasingRule g m) (size : m = N d) (s : G.State) :
    Label d ≃ {p // p ∈ G.ask s} :=
  (κ d).trans (Finset.equivFinOfCardEq ((G.ask_card s).trans size)).symm

def microInitial (d : ℕ) {g m} (G : SetChasingRule g m) : MicroState d G := ⟨labelZero d, G.initial⟩

def microPosition {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (st : MicroState d G) :
    Config (d + 1) := joinConfig (helperEmbed S st.label) (G.pos st.outer : ℝ)

def microRequest {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) : Request (d + 1) :=
  joinConfig (helperEmbed S (request st.label)) ((blockEquiv G size st.outer st.label).val : ℝ)

def microSupport {d h η} (S : Scales d h η) (g : OuterGeometry) : Fin (d + 1) → Finset ℝ :=
  Fin.lastCases (g.Y.image (fun n : ℕ => (n : ℝ))) (helperSupport S)

def microStep {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (i : Fin (d + 1)) : MicroState d G :=
  Fin.lastCases
    ⟨st.label, G.step st.outer (blockEquiv G size st.outer st.label).val⟩
    (fun j => ⟨labelUpdate st.label j (labelCoord (request st.label) j), st.outer⟩) i

@[simp] theorem microStep_helper {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (i : Fin d) :
    microStep G size st i.castSucc = ⟨labelUpdate st.label i (labelCoord (request st.label) i), st.outer⟩ := by
  simp [microStep]

@[simp] theorem microStep_outer {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) :
    microStep G size st (Fin.last d) = ⟨st.label, G.step st.outer (blockEquiv G size st.outer st.label).val⟩ := by
  simp [microStep]

theorem helperEmbed_update {d h η} (S : Scales d h η) (a : Label d) (i : Fin d) (v : Bits (N i.val)) :
    helperEmbed S (labelUpdate a i v) = Function.update (helperEmbed S a) i (digitEmbed (S.Λ : ℝ) (S.δ i) v) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [helperEmbed]
  · simp [helperEmbed, labelCoord_update_ne a i v j hj, Function.update_of_ne hj]

theorem microStep_position {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) (i : Fin (d + 1)) :
    microPosition S G (microStep G size st i) =
      Function.update (microPosition S G st) i (microRequest S G size st i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [microStep_outer, microPosition, microRequest, joinConfig_last,
      G.step_pos st.outer _ (blockEquiv G size st.outer st.label).property]
    exact (joinConfig_update_last _ _ _).symm
  · simp only [microStep_helper, microPosition, microRequest, joinConfig_castSucc, helperEmbed_update]
    exact (joinConfig_update_helper _ _ _ j).symm

theorem microInitial_position {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) :
    microPosition S G (microInitial d G) = zeroConfig (d + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [microPosition, microInitial, G.initial_pos, zeroConfig]

theorem microSupport_zero {d h η} (S : Scales d h η) (g : OuterGeometry) :
    ∀ i, 0 ∈ microSupport S g i := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [microSupport, Fin.lastCases_last]
    exact Finset.mem_image.mpr ⟨0, g.zero_mem, by simp⟩
  · simp only [microSupport, Fin.lastCases_castSucc]
    exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, digitEmbed_zero _ _ _⟩

theorem microRequest_supported {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) : InSupport (microSupport S g) (microRequest S G size st) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [microSupport, Fin.lastCases_last, microRequest, joinConfig_last]
    exact Finset.mem_image.mpr ⟨_, G.ask_mem st.outer (blockEquiv G size st.outer st.label).property, rfl⟩
  · simpa only [microRequest, joinConfig_castSucc, microSupport, Fin.lastCases_castSucc] using!
      helperEmbed_supported S (request st.label) j

theorem microPosition_supported {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (st : MicroState d G) : InSupport (microSupport S g) (microPosition S G st) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [microSupport, Fin.lastCases_last, microPosition, joinConfig_last]
    exact Finset.mem_image.mpr ⟨G.pos st.outer, G.pos_mem st.outer, rfl⟩
  · simpa only [microPosition, joinConfig_castSucc, microSupport, Fin.lastCases_castSucc] using!
      helperEmbed_supported S st.label j

theorem micro_request_unserved {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) : ¬ Serves (microPosition S G st) (microRequest S G size st) := by
  rintro ⟨i, hi⟩
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hi
    simp only [microPosition, microRequest, joinConfig_last] at hi
    have heq : G.pos st.outer = (blockEquiv G size st.outer st.label).val := by
      exact_mod_cast hi
    apply G.avoids st.outer
    rw [heq]
    exact (blockEquiv G size st.outer st.label).property
  · intro hi
    simp only [microPosition, microRequest, joinConfig_castSucc, helperEmbed] at hi
    apply request_ne st.label j
    exact digitEmbed_injective _ _ S.base_ge (S.δ_pos j) hi.symm

def comparisonHelpers {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) (p : ℕ) (hp : p ∈ G.ask st.outer) : Config d :=
  helperEmbed S (phi st.label ((blockEquiv G size st.outer).symm ⟨p, hp⟩))

def comparisonPosition {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) (p : ℕ) (hp : p ∈ G.ask st.outer) : Config (d + 1) :=
  joinConfig (comparisonHelpers S G size st p hp) (p : ℝ)

theorem micro_comparison_serves {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) (p : ℕ) (hp : p ∈ G.ask st.outer) :
    Serves (comparisonPosition S G size st p hp) (microRequest S G size st) := by
  classical
  let b := (blockEquiv G size st.outer).symm ⟨p, hp⟩
  by_cases hb : b = st.label
  · refine ⟨Fin.last d, ?_⟩
    simp only [comparisonPosition, microRequest, joinConfig_last]
    have hval := congrArg Subtype.val ((blockEquiv G size st.outer).apply_symm_apply ⟨p, hp⟩)
    change (blockEquiv G size st.outer b).val = p at hval
    rw [hb] at hval
    exact_mod_cast hval.symm
  · obtain ⟨i, hi⟩ := phi_serves st.label b hb
    refine ⟨i.castSucc, ?_⟩
    simp only [comparisonPosition, microRequest, joinConfig_castSucc, comparisonHelpers, helperEmbed]
    change digitEmbed (S.Λ : ℝ) (S.δ i) (labelCoord (phi st.label b) i) =
      digitEmbed (S.Λ : ℝ) (S.δ i) (labelCoord (request st.label) i)
    rw [hi]

theorem micro_comparison_supported {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) (p : ℕ) (hp : p ∈ G.ask st.outer) :
    InSupport (microSupport S g) (comparisonPosition S G size st p hp) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [comparisonPosition, joinConfig_last, microSupport, Fin.lastCases_last]
    exact Finset.mem_image.mpr ⟨p, G.ask_mem st.outer hp, rfl⟩
  · simpa only [comparisonPosition, joinConfig_castSucc, microSupport, Fin.lastCases_castSucc,
      comparisonHelpers] using helperEmbed_supported S (phi st.label ((blockEquiv G size st.outer).symm ⟨p, hp⟩)) j

theorem micro_request_spec {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (st : MicroState d G) :
    InSupport (microSupport S g) (microRequest S G size st) ∧
    ¬ Serves (microPosition S G st) (microRequest S G size st) ∧
    ∀ p (hp : p ∈ G.ask st.outer),
      Serves (comparisonPosition S G size st p hp) (microRequest S G size st) ∧
      InSupport (microSupport S g) (comparisonPosition S G size st p hp) :=
  ⟨microRequest_supported S G size st, micro_request_unserved S G size st,
    fun p hp => ⟨micro_comparison_serves S G size st p hp, micro_comparison_supported S G size st p hp⟩⟩

theorem micro_helper_tracking {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G) (i : Fin d)
    (p : ℕ) (hp : p ∈ G.ask st.outer) :
    d1 (comparisonHelpers S G size st p hp)
      (comparisonHelpers S G size ⟨labelUpdate st.label i (labelCoord (request st.label) i), st.outer⟩ p hp) ≤
      η / (h : ℝ) * d1 (helperEmbed S st.label) (helperEmbed S (labelUpdate st.label i (labelCoord (request st.label) i))) := by
  exact helper_request_correction S hh hη st.label _ i

end GeneralizedKServer.TowerLowerBound

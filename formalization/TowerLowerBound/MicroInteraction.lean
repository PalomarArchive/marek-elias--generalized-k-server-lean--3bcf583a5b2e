module

public import TowerLowerBound.PrefixBound
public import TowerLowerBound.Certificate

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! The genuine causal interaction with an arbitrary lazy full-line algorithm.
Ordinary recursion on micro-request count supplies every prefix, even if one
outer block continues forever. All geometric constants precede the algorithm. -/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def selectedMove {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (A : OnlineAlg (d + 1)) (hist : List (Request (d + 1))) (st : MicroState d G) : Fin (d + 1) := by
  classical
  exact if ex : ∃ i : Fin (d + 1), A.pos (hist ++ [microRequest S G size st]) =
      Function.update (microPosition S G st) i (microRequest S G size st i)
    then Classical.choose ex else Fin.last d

theorem selectedMove_position {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (lazy : IsLazy A)
    (hist : List (Request (d + 1))) (st : MicroState d G) (old : A.pos hist = microPosition S G st) :
    A.pos (hist ++ [microRequest S G size st]) =
      microPosition S G (microStep G size st (selectedMove S G size A hist st)) := by
  classical
  have unserved : ¬ Serves (A.pos hist) (microRequest S G size st) := by
    rw [old]; exact micro_request_unserved S G size st
  obtain ⟨i, _, move⟩ := (lazy hist (microRequest S G size st)).2 unserved
  rw [old] at move
  have ex : ∃ i : Fin (d + 1), A.pos (hist ++ [microRequest S G size st]) =
      Function.update (microPosition S G st) i (microRequest S G size st i) := ⟨i, move⟩
  rw [microStep_position]
  unfold selectedMove
  rw [dif_pos ex]
  exact Classical.choose_spec ex

def interactionEvents {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (A : OnlineAlg (d + 1)) : ℕ → List (Fin (d + 1))
  | 0 => []
  | n + 1 =>
      let es := interactionEvents S G size A n
      let st := microFinal G size (microInitial d G) es
      let hist := microRequests S G size (microInitial d G) es
      es ++ [selectedMove S G size A hist st]

theorem interactionEvents_length {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (n : ℕ) : (interactionEvents S G size A n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [interactionEvents, List.length_append, List.length_singleton, ih]

theorem interactionRequests_snoc {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (n : ℕ) :
    microRequests S G size (microInitial d G) (interactionEvents S G size A (n + 1)) =
      microRequests S G size (microInitial d G) (interactionEvents S G size A n) ++
      [microRequest S G size (microFinal G size (microInitial d G) (interactionEvents S G size A n))] := by
  rw [interactionEvents, microRequests_snoc]

theorem interactionFinal_snoc {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (n : ℕ) :
    microFinal G size (microInitial d G) (interactionEvents S G size A (n + 1)) =
      microStep G size (microFinal G size (microInitial d G) (interactionEvents S G size A n))
        (selectedMove S G size A
          (microRequests S G size (microInitial d G) (interactionEvents S G size A n))
          (microFinal G size (microInitial d G) (interactionEvents S G size A n))) := by
  rw [interactionEvents, microFinal_snoc]

theorem interaction_position {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (lazy : IsLazy A) (n : ℕ) :
    A.pos (microRequests S G size (microInitial d G) (interactionEvents S G size A n)) =
      microPosition S G (microFinal G size (microInitial d G) (interactionEvents S G size A n)) := by
  induction n with
  | zero => exact A.initial.trans (microInitial_position S G).symm
  | succ n ih =>
    rw [interactionRequests_snoc, interactionFinal_snoc]
    exact selectedMove_position S G size A lazy _ _ ih

theorem interaction_cost_eq {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (lazy : IsLazy A) (n : ℕ) :
    algCost A (microRequests S G size (microInitial d G) (interactionEvents S G size A n)) =
      microCost S G size (microInitial d G) (interactionEvents S G size A n) := by
  induction n with
  | zero => simp [interactionEvents, microRequests, algCost, microCost]
  | succ n ih =>
    rw [interactionRequests_snoc, algCost, historyCost_snoc]
    have old := interaction_position S G size A lazy n
    have next := interaction_position S G size A lazy (n + 1)
    rw [interactionRequests_snoc, interactionFinal_snoc] at next
    rw [old, next]
    change algCost A (microRequests S G size (microInitial d G) (interactionEvents S G size A n)) + _ = _
    rw [ih, interactionEvents, microCost_snoc]

theorem interaction_supported {d h η g m} (S : Scales d h η) (G : SetChasingRule g m)
    (size : m = N d) (A : OnlineAlg (d + 1)) (lazy : IsLazy A) (n : ℕ) :
    AllRequestsIn (microSupport S g)
      (microRequests S G size (microInitial d G) (interactionEvents S G size A n)) ∧
    InSupport (microSupport S g)
      (A.pos (microRequests S G size (microInitial d G) (interactionEvents S G size A n))) := by
  constructor
  · exact microRequests_supported S G size _ _
  · rw [interaction_position S G size A lazy n]
    exact microPosition_supported S G _

/-- The exact Milestone 1 certificate for any lazy full-line algorithm, with
constants fixed before the algorithm and every finite micro-prefix accounted for. -/
theorem lazy_algorithm_prefix_certificate {d h η g m} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (G : SetChasingRule g m) (size : m = N d) (certificate : RuleCertificate G (Fin h))
    (A : OnlineAlg (d + 1)) (lazy : IsLazy A) :
    FinitePrefixCertificate A (microSupport S g) h η
      ((g.B : ℝ) + (h : ℝ) * (g.D : ℝ) + η) S.moveFloor := by
  intro n
  let es := interactionEvents S G size A n
  let σ := microRequests S G size (microInitial d G) es
  obtain ⟨P, feasible, bound⟩ := lifted_prefix_bound S hh hη G size certificate es
  have lengthEvents : es.length = n := interactionEvents_length S G size A n
  have costEq : algCost A σ = microCost S G size (microInitial d G) es :=
    interaction_cost_eq S G size A lazy n
  refine ⟨σ, P, ?_, microRequests_supported S G size _ _, ?_, feasible, ?_⟩
  · exact (microRequests_length S G size _ _).trans lengthEvents
  · have growth := microCost_growth S G size (microInitial d G) es
    rw [lengthEvents, ← costEq] at growth
    exact growth
  · rw [costEq]
    exact bound

/-- Fully instantiated quantitative lifting. No geometric, tracking, causal-run,
or outer-construction hypothesis remains. `LowerBound.lean` assembles the public
lower-bound theorems from this endpoint. -/
theorem exists_lifted_prefix_certificates (d : ℕ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ (M : Fin (d + 1) → Finset ℝ) (C ν : ℝ), (∀ i, 0 ∈ M i) ∧ 0 < ν ∧
      ∀ A : OnlineAlg (d + 1), IsLazy A →
        FinitePrefixCertificate A M (2 ^ (N d - 1)) η C ν := by
  let n := N d - 1
  let h := 2 ^ n
  let g := outerGeometry n
  let G := outerRule n
  have hh : 0 < h := Nat.pow_pos (by decide)
  have size : n + 1 = N d := Nat.sub_add_cancel (N_pos d)
  obtain ⟨S⟩ := exists_scales d h hd hh η hη
  have outerCert : RuleCertificate G (Fin h) := fun xs hv => set_chasing_prefix_bound n xs hv
  refine ⟨microSupport S g, (g.B : ℝ) + (h : ℝ) * (g.D : ℝ) + η, S.moveFloor,
    microSupport_zero S g, S.moveFloor_pos, ?_⟩
  intro A lazy
  exact lazy_algorithm_prefix_certificate S hh hη G size outerCert A lazy

end GeneralizedKServer.TowerLowerBound

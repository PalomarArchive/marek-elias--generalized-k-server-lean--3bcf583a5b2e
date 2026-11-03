module

public import TowerLowerBound.SetChasingRule

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Episode lifting and serving-vertex splicing for the outer adversary. -/

open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

theorem bool_sum_split (f : Bool → ℕ) (side : Bool) :
    (∑ b, f b) = f side + f (!side) := by
  cases side <;> simp [Fintype.sum_bool, Nat.add_comm]

def SetTrace.lift {g : OuterGeometry} {Q : List (Finset ℕ)} (P : SetTrace g.Y 0 Q)
    (side : Bool) : SetTrace (doubleGeometry g).Y (outerAnchor g side) (Q.map (liftRequest g side)) where
  points := P.points.map (outerAnchor g side + ·)
  start_mem := outerAnchor_mem g side
  admissible := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    exact P.admissible.imp (fun x S h => ⟨shifted_mem_lift g side h.1, outer_shift_mem g side h.2⟩)

@[simp] theorem SetTrace.lift_cost {g : OuterGeometry} {Q} (P : SetTrace g.Y 0 Q) (side : Bool) :
    (P.lift side).cost = P.cost := by
  simpa only [SetTrace.lift, SetTrace.cost, Nat.add_zero] using! lineCost_shift (outerAnchor g side) 0 P.points

@[simp] theorem SetTrace.lift_end {g : OuterGeometry} {Q} (P : SetTrace g.Y 0 Q) (side : Bool) :
    lineEnd (outerAnchor g side) (P.lift side).points = outerAnchor g side + lineEnd 0 P.points := by
  simpa only [SetTrace.lift, Nat.add_zero] using! lineEnd_shift (outerAnchor g side) 0 P.points

theorem inactive_mem_lift_history (g : OuterGeometry) (side : Bool) (Q : List (Finset ℕ)) :
    ∀ S ∈ Q.map (liftRequest g side), outerAnchor g (!side) ∈ S := by
  intro S hS
  obtain ⟨T, _, rfl⟩ := List.mem_map.mp hS
  exact inactive_mem_lift g side T

def sideFamily {I : Type} (g : OuterGeometry) (Q : List (Finset ℕ)) (side : Bool)
    (A : I → SetTrace (doubleGeometry g).Y (outerAnchor g side) Q)
    (B : I → SetTrace (doubleGeometry g).Y (outerAnchor g (!side)) Q) :
    (b : Bool) → I → SetTrace (doubleGeometry g).Y (outerAnchor g b) Q := by
  cases side
  · intro b; cases b
    · exact A
    · exact B
  · intro b; cases b
    · exact B
    · exact A

theorem sideFamily_sum {I : Type} [Fintype I] (g : OuterGeometry) (Q : List (Finset ℕ)) (side : Bool)
    (A : I → SetTrace (doubleGeometry g).Y (outerAnchor g side) Q)
    (B : I → SetTrace (doubleGeometry g).Y (outerAnchor g (!side)) Q) :
    (∑ b, ∑ i, (sideFamily g Q side A B b i).cost) = (∑ i, (A i).cost) + ∑ i, (B i).cost := by
  cases side
  · simpa only [sideFamily, Fintype.sum_bool] using!
      Nat.add_comm (∑ i, (B i).cost) (∑ i, (A i).cost)
  · simp [sideFamily]

/-- A completed episode ends at a serving point of the pending request. The
return to the anchor is charged only through `splice_cost`, never as service. -/
theorem completed_episode_splice {g : OuterGeometry} {Q S R} (P : SetTrace g.Y 0 Q) (side : Bool)
    (q : ℕ) (hq : q ∈ S) (hy : q ∈ g.Y)
    (T : SetTrace (doubleGeometry g).Y (outerAnchor g side) R) :
    (((P.snoc S q hq hy).lift side).append T).cost ≤ P.cost + 2 * g.D + T.cost := by
  have hP := outer_distance_le g (lineEnd_mem g.Y g.zero_mem P.supported) hy
  have hqD := g.bounded q hy
  have splice := ((P.snoc S q hq hy).lift side).splice_cost T
  simp only [SetTrace.lift_cost, SetTrace.snoc_cost, SetTrace.lift_end, SetTrace.snoc_end] at splice
  have hreturn : Nat.dist (outerAnchor g side + q) (outerAnchor g side) = q := by
    simp [Nat.dist]
  rw [hreturn] at splice
  omega

def RuleCertificate {g m} (G : SetChasingRule g m) (I : Type) [Fintype I] : Prop :=
  ∀ xs, G.Valid G.initial xs → ∃ P : I → SetTrace g.Y 0 (G.requests G.initial xs),
    (∑ i, (P i).cost) ≤ G.cost G.initial xs + g.B

end GeneralizedKServer.TowerLowerBound

module

public import TowerLowerBound.MicroRequests

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Finite micro-event runs. An event names the unique requested coordinate to
move. No definition recurses on the time at which an outer block ends. -/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def microFinal {d g m} (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G) :
    List (Fin (d + 1)) → MicroState d G
  | [] => st
  | i :: is => microFinal G size (microStep G size st i) is

def microRequests {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) : List (Fin (d + 1)) → List (Request (d + 1))
  | [] => []
  | i :: is => microRequest S G size st :: microRequests S G size (microStep G size st i) is

def microCost {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) : List (Fin (d + 1)) → ℝ
  | [] => 0
  | i :: is => d1 (microPosition S G st) (microPosition S G (microStep G size st i)) +
      microCost S G size (microStep G size st i) is

def microAuxCost {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) : List (Fin (d + 1)) → ℝ
  | [] => 0
  | i :: is => d1 (helperEmbed S st.label) (helperEmbed S (microStep G size st i).label) +
      microAuxCost S G size (microStep G size st i) is

def outerReplies {d g m} (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G) :
    List (Fin (d + 1)) → List ℕ
  | [] => []
  | i :: is => if i = Fin.last d then
      (blockEquiv G size st.outer st.label).val :: outerReplies G size (microStep G size st i) is
    else outerReplies G size (microStep G size st i) is

/-- One extra pending outer request is retained uniformly, even at an exact
block boundary. Its serving point is unused when the micro-prefix has ended. -/
def extendedRequests {d g m} (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G) :
    List (Fin (d + 1)) → List (Finset ℕ)
  | [] => [G.ask st.outer]
  | i :: is => if i = Fin.last d then
      G.ask st.outer :: extendedRequests G size (microStep G size st i) is
    else extendedRequests G size (microStep G size st i) is

theorem microFinal_append {d g m} (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G)
    (xs ys : List (Fin (d + 1))) :
    microFinal G size st (xs ++ ys) = microFinal G size (microFinal G size st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih => exact ih _

theorem microRequests_append {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs ys : List (Fin (d + 1))) :
    microRequests S G size st (xs ++ ys) = microRequests S G size st xs ++
      microRequests S G size (microFinal G size st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append, microRequests, microFinal, ih]

theorem microCost_append {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs ys : List (Fin (d + 1))) :
    microCost S G size st (xs ++ ys) = microCost S G size st xs +
      microCost S G size (microFinal G size st xs) ys := by
  induction xs generalizing st with
  | nil => simp [microCost, microFinal]
  | cons i xs ih => simp only [List.cons_append, microCost, microFinal, ih, add_assoc]

theorem microRequests_length {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) : (microRequests S G size st xs).length = xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih => simp [microRequests, ih]

theorem microFinal_snoc {d g m} (G : SetChasingRule g m) (size : m = N d) (st : MicroState d G)
    (es : List (Fin (d + 1))) (i : Fin (d + 1)) :
    microFinal G size st (es ++ [i]) = microStep G size (microFinal G size st es) i := by
  rw [microFinal_append]; rfl

theorem microRequests_snoc {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (es : List (Fin (d + 1))) (i : Fin (d + 1)) :
    microRequests S G size st (es ++ [i]) = microRequests S G size st es ++
      [microRequest S G size (microFinal G size st es)] := by
  rw [microRequests_append]; rfl

theorem microCost_snoc {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (es : List (Fin (d + 1))) (i : Fin (d + 1)) :
    microCost S G size st (es ++ [i]) = microCost S G size st es +
      d1 (microPosition S G (microFinal G size st es))
        (microPosition S G (microStep G size (microFinal G size st es) i)) := by
  rw [microCost_append]
  simp [microCost]

theorem microRequests_supported {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    AllRequestsIn (microSupport S g) (microRequests S G size st xs) := by
  induction xs generalizing st with
  | nil => simp [AllRequestsIn, microRequests]
  | cons i xs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact microRequest_supported S G size st
    · exact ih _ r hr

theorem outerReplies_valid {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) : G.Valid st.outer (outerReplies G size st xs) := by
  induction xs generalizing st with
  | nil => trivial
  | cons i xs ih =>
    revert i
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [outerReplies, if_true, microStep_outer, SetChasingRule.Valid]
      exact ⟨(blockEquiv G size st.outer st.label).property,
        ih ⟨st.label, G.step st.outer (blockEquiv G size st.outer st.label).val⟩⟩
    · simpa only [outerReplies, if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper] using!
        ih (microStep G size st j.castSucc)

theorem outerReplies_run {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    G.run st.outer (outerReplies G size st xs) = (microFinal G size st xs).outer := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [outerReplies, if_true, microStep_outer, SetChasingRule.run, microFinal] using!
        ih (microStep G size st (Fin.last d))
    · simpa only [outerReplies, if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper, microFinal] using!
        ih (microStep G size st j.castSucc)

theorem extendedRequests_eq {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    extendedRequests G size st xs = G.requests st.outer (outerReplies G size st xs) ++
      [G.ask (G.run st.outer (outerReplies G size st xs))] := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [extendedRequests, outerReplies, if_true, microStep_outer,
        SetChasingRule.requests, SetChasingRule.run, List.cons_append]
      congr 1
      exact ih ⟨st.label, G.step st.outer (blockEquiv G size st.outer st.label).val⟩
    · simpa only [extendedRequests, outerReplies, if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper] using!
        ih (microStep G size st j.castSucc)

theorem extendedRequests_cons {d g m} (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    ∃ Q, extendedRequests G size st xs = G.ask st.outer :: Q := by
  rw [extendedRequests_eq]
  cases he : outerReplies G size st xs with
  | nil => exact ⟨[], by simp [SetChasingRule.requests, SetChasingRule.run]⟩
  | cons p ps => exact ⟨_, rfl⟩

theorem microAux_nonneg {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) : 0 ≤ microAuxCost S G size st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih => exact add_nonneg (d1_nonneg _ _) (ih _)

theorem microCost_split {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    microCost S G size st xs = microAuxCost S G size st xs +
      (G.cost st.outer (outerReplies G size st xs) : ℝ) := by
  induction xs generalizing st with
  | nil => simp [microCost, microAuxCost, outerReplies, SetChasingRule.cost]
  | cons i xs ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hp := (blockEquiv G size st.outer st.label).property
      simp only [microCost, microAuxCost, outerReplies, if_true, microStep_outer,
        microPosition, d1_join, d1_self, SetChasingRule.cost, Nat.cast_add, zero_add,
        G.step_pos st.outer _ hp, nat_dist_cast]
      rw [ih]
      ring
    · simp only [microCost, microAuxCost, outerReplies,
        if_neg (ne_of_lt (Fin.castSucc_lt_last j)), microStep_helper, microPosition, d1_join,
        sub_self, abs_zero, add_zero]
      rw [ih]
      ring

theorem micro_step_lower {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (i : Fin (d + 1)) :
    S.moveFloor ≤ d1 (microPosition S G st) (microPosition S G (microStep G size st i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hp := (blockEquiv G size st.outer st.label).property
    have hm := G.reply_move_ge_one st.outer _ hp
    have hmR : (1 : ℝ) ≤ (Nat.dist (G.pos st.outer) (blockEquiv G size st.outer st.label).val : ℝ) := by
      exact_mod_cast hm
    simpa only [microStep_outer, microPosition, d1_join, d1_self, G.step_pos st.outer _ hp,
      zero_add, ← nat_dist_cast] using S.moveFloor_le_one.trans hmR
  · have ne : labelCoord st.label j ≠ labelCoord (labelUpdate st.label j (labelCoord (request st.label) j)) j := by
      rw [labelCoord_update_same]; exact Ne.symm (request_ne st.label j)
    simpa only [microStep_helper, microPosition, d1_join, sub_self, abs_zero, add_zero] using!
      helper_move_lower S st.label (labelUpdate st.label j (labelCoord (request st.label) j)) j ne

theorem microCost_growth {d h η g m} (S : Scales d h η) (G : SetChasingRule g m) (size : m = N d)
    (st : MicroState d G) (xs : List (Fin (d + 1))) :
    (xs.length : ℝ) * S.moveFloor ≤ microCost S G size st xs := by
  induction xs generalizing st with
  | nil => simp [microCost]
  | cons i xs ih =>
    have := micro_step_lower S G size st i
    have := ih (microStep G size st i)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, microCost]
    nlinarith

end GeneralizedKServer.TowerLowerBound

module

public import TowerLowerBound.SetChasingEpisodes

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Every-prefix comparison theorem for the causal outer adversary

The induction accumulates the lower history of the current episode. An internal
reply extends it; a switch closes it with a serving point of the pending lower
request and splices the suffix through the anchor. Only the last episode keeps
its lower-level additive constant. Comparisons may be reselected for each prefix.
-/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

/-- Comparisons initially placed at their own copy's anchor. The global move of
the right-hand group from zero is added exactly once in `double_rule_certificate`. -/
theorem double_episode_bound {g m} (G : SetChasingRule g m) (I : Type) [Fintype I]
    (hcard : Fintype.card I = g.h) (certificate : RuleCertificate G I)
    (side : Bool) (hist xs : List ℕ) (hp : G.Valid G.initial hist)
    (hv : (doubleRule G).Valid (side, G.run G.initial hist) xs) :
    ∃ P : (b : Bool) → I → SetTrace (doubleGeometry g).Y (outerAnchor g b)
      ((G.requests G.initial hist).map (liftRequest g side) ++
        (doubleRule G).requests (side, G.run G.initial hist) xs),
      (∑ b, ∑ i, (P b i).cost) ≤
        G.cost G.initial hist + (doubleRule G).cost (side, G.run G.initial hist) xs + g.B := by
  have main : ∀ n : ℕ, ∀ xs : List ℕ, xs.length = n → ∀ (side : Bool) (hist : List ℕ),
      G.Valid G.initial hist → (doubleRule G).Valid (side, G.run G.initial hist) xs →
      ∃ P : (b : Bool) → I → SetTrace (doubleGeometry g).Y (outerAnchor g b)
        ((G.requests G.initial hist).map (liftRequest g side) ++
          (doubleRule G).requests (side, G.run G.initial hist) xs),
        (∑ b, ∑ i, (P b i).cost) ≤
          G.cost G.initial hist + (doubleRule G).cost (side, G.run G.initial hist) xs + g.B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro xs hlen side hist hp hv
      cases xs with
      | nil =>
        obtain ⟨P, hP⟩ := certificate hist hp
        simp only [SetChasingRule.requests, SetChasingRule.cost, Nat.add_zero]
        rw [List.append_nil]
        refine ⟨sideFamily g _ side (fun i => (P i).lift side)
          (fun _ => SetTrace.stationary (outerAnchor g (!side)) _ (outerAnchor_mem g (!side))
            (inactive_mem_lift_history g side _)), ?_⟩
        rw [sideFamily_sum]
        simpa using! hP
      | cons p tail =>
        let s := G.run G.initial hist
        have hsmall : tail.length < n := by simp only [List.length_cons] at hlen; omega
        by_cases ha : p = outerAnchor g (!side)
        · subst p
          have validTail : (doubleRule G).Valid (!side, G.initial) tail := by
            simpa only [doubleRule_step, doubleStep_switch] using! hv.2
          have recur := ih tail.length hsmall tail rfl (!side) [] (by trivial) validTail
          simp only [SetChasingRule.requests, SetChasingRule.run, SetChasingRule.cost,
            List.map_nil, List.nil_append, Nat.zero_add] at recur
          obtain ⟨T, hT⟩ := recur
          obtain ⟨P, hP⟩ := certificate hist hp
          obtain ⟨q, hq⟩ := G.ask_nonempty s
          have hy := G.ask_mem s hq
          let Q := G.requests G.initial hist ++ [G.ask s]
          let R := (doubleRule G).requests (!side, G.initial) tail
          let A : I → SetTrace (doubleGeometry g).Y (outerAnchor g side)
              (Q.map (liftRequest g side) ++ R) :=
            fun i => (((P i).snoc (G.ask s) q hq hy).lift side).append (T side i)
          let W := SetTrace.stationary (outerAnchor g (!side)) (Q.map (liftRequest g side))
            (outerAnchor_mem g (!side)) (inactive_mem_lift_history g side Q)
          let B : I → SetTrace (doubleGeometry g).Y (outerAnchor g (!side))
              (Q.map (liftRequest g side) ++ R) := fun i => W.append (T (!side) i)
          have hA : (∑ i, (A i).cost) ≤ (∑ i, (P i).cost) + 2 * g.h * g.D + ∑ i, (T side i).cost := by
            calc
              (∑ i, (A i).cost) ≤ ∑ i, ((P i).cost + 2 * g.D + (T side i).cost) :=
                Finset.sum_le_sum (fun i _ => completed_episode_splice (P i) side q hq hy (T side i))
              _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
                  Nat.cast_id]
                ring
          have hB : (∑ i, (B i).cost) ≤ ∑ i, (T (!side) i).cost := by
            apply Finset.sum_le_sum
            intro i _
            have bound := W.splice_cost (T (!side) i)
            simpa only [W, SetTrace.stationary_cost, SetTrace.stationary_end, Nat.dist_self,
              Nat.zero_add] using bound
          have split : (∑ b, ∑ i, (T b i).cost) =
              (∑ i, (T side i).cost) + ∑ i, (T (!side) i).cost := by
            exact bool_sum_split (fun b => ∑ i, (T b i).cost) side
          rw [split] at hT
          have pays := outer_switch_pays g side (G.pos_mem s)
          have heq : (G.requests G.initial hist).map (liftRequest g side) ++
              (doubleRule G).requests (side, G.run G.initial hist) (outerAnchor g (!side) :: tail) =
              Q.map (liftRequest g side) ++ R := by
            simp only [Q, R, SetChasingRule.requests, doubleRule_ask, doubleRule_step,
              doubleStep_switch, List.map_append, List.map_singleton, List.append_assoc,
              List.singleton_append]
            rfl
          rw [heq]
          refine ⟨sideFamily g _ side A B, ?_⟩
          rw [sideFamily_sum]
          simp only [SetChasingRule.cost, doubleRule_pos, doubleRule_step, doubleStep_switch]
          change (∑ i, (A i).cost) + (∑ i, (B i).cost) ≤
            G.cost G.initial hist +
              (Nat.dist (outerAnchor g side + G.pos s) (outerAnchor g (!side)) +
                (doubleRule G).cost (!side, G.initial) tail) + g.B
          omega
        · have active : p ∈ (G.ask s).image (outerAnchor g side + ·) := by
            rcases Finset.mem_union.mp hv.1 with h | h
            · exact h
            · exact (ha (Finset.mem_singleton.mp h)).elim
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp active
          have hp' : G.Valid G.initial (hist ++ [q]) :=
            (G.valid_append _ _ _).mpr ⟨hp, hq, trivial⟩
          have step : (doubleRule G).step (side, G.run G.initial hist) (outerAnchor g side + q) =
              (side, G.step (G.run G.initial hist) q) :=
            doubleStep_internal G side (G.run G.initial hist) q hq
          have validTail : (doubleRule G).Valid (side, G.run G.initial (hist ++ [q])) tail := by
            rw [G.run_snoc]
            simpa only [step] using! hv.2
          have recur := ih tail.length hsmall tail rfl side (hist ++ [q]) hp' validTail
          have heq : (G.requests G.initial (hist ++ [q])).map (liftRequest g side) ++
              (doubleRule G).requests (side, G.run G.initial (hist ++ [q])) tail =
              (G.requests G.initial hist).map (liftRequest g side) ++
                (doubleRule G).requests (side, G.run G.initial hist) ((outerAnchor g side + q) :: tail) := by
            simp only [G.requests_snoc, G.run_snoc, SetChasingRule.requests, doubleRule_ask,
              step, List.map_append,
              List.map_singleton, List.append_assoc, List.singleton_append]
          have hcost : G.cost G.initial (hist ++ [q]) +
              (doubleRule G).cost (side, G.run G.initial (hist ++ [q])) tail =
              G.cost G.initial hist +
                (doubleRule G).cost (side, G.run G.initial hist) ((outerAnchor g side + q) :: tail) := by
            simp only [G.cost_snoc, G.run_snoc, SetChasingRule.cost, doubleRule_pos,
              step, Nat.dist_add_add_left, Nat.add_assoc]
          rw [heq, hcost] at recur
          exact recur
  exact main xs.length xs rfl side hist hp hv

theorem double_rule_certificate {g m} (G : SetChasingRule g m) (I : Type) [Fintype I]
    (hcard : Fintype.card I = g.h) (certificate : RuleCertificate G I) :
    RuleCertificate (doubleRule G) (Bool × I) := by
  intro xs hv
  have recur := double_episode_bound G I hcard certificate false [] xs (by trivial) hv
  simp only [SetChasingRule.requests, SetChasingRule.run, SetChasingRule.cost,
    List.map_nil, List.nil_append, Nat.zero_add] at recur
  obtain ⟨P, hP⟩ := recur
  refine ⟨fun i => (P i.1 i.2).rebase 0 (doubleGeometry g).zero_mem, ?_⟩
  calc
    (∑ i : Bool × I, ((P i.1 i.2).rebase 0 (doubleGeometry g).zero_mem).cost) ≤
        ∑ b, ∑ i, (Nat.dist 0 (outerAnchor g b) + (P b i).cost) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun i _ => (P b i).rebase_cost _ _))
    _ = g.h * outerGap g + ∑ b, ∑ i, (P b i).cost := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        Fintype.sum_bool, outerAnchor, Bool.false_eq_true, if_false, if_true, Nat.dist_zero_left,
        Nat.mul_zero, Nat.cast_id]
      ring
    _ ≤ (doubleRule G).cost (doubleRule G).initial xs + (doubleGeometry g).B := by
      change _ ≤ (doubleRule G).cost (false, G.initial) xs + (g.h * outerGap g + g.B)
      omega

/-- Recursive comparison indices: one at set size one, two groups at each step. -/
def OuterIndex : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × OuterIndex n

instance outerIndexFintype : (n : ℕ) → Fintype (OuterIndex n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
      change Fintype (Bool × OuterIndex n)
      letI := outerIndexFintype n
      infer_instance

theorem outer_index_card (n : ℕ) : Fintype.card (OuterIndex n) = (outerGeometry n).h := by
  induction n with
  | zero => simp [OuterIndex, outerGeometry]
  | succ n ih =>
    change Fintype.card (Bool × OuterIndex n) = 2 * (outerGeometry n).h
    rw [Fintype.card_prod, Fintype.card_bool, ih]

/-- The construction contract is discharged by induction, not assumed at the
public endpoint. It applies to every valid finite response history. -/
theorem outer_rule_certificate (n : ℕ) : RuleCertificate (outerRule n) (OuterIndex n) := by
  induction n with
  | zero =>
    intro xs hv
    let P := baseRule.responseTrace baseRule.initial xs hv
    refine ⟨fun _ : PUnit => P, ?_⟩
    change (∑ _ : PUnit, P.cost) ≤ baseRule.cost baseRule.initial xs
    have heq : P.cost = baseRule.cost baseRule.initial xs :=
      (baseRule.cost_eq_lineCost baseRule.initial xs hv).symm
    simpa using! heq.le
  | succ n ih =>
    exact double_rule_certificate (outerRule n) (OuterIndex n) (outer_index_card n) ih

def outerIndexEquivFin (n : ℕ) : OuterIndex n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq ((outer_index_card n).trans (outer_comparison_count n))

/-- Lemma 4.1, indexed by `n = m - 1`: exactly `2^n` feasible comparisons,
all starting at zero, all supported, with total cost at most responder cost + B.
The requests come from the implemented causal rule, not a post-hoc selection. -/
theorem set_chasing_prefix_bound (n : ℕ) (xs : List ℕ)
    (hv : (outerRule n).Valid (outerRule n).initial xs) :
    ∃ P : Fin (2 ^ n) → SetTrace (outerGeometry n).Y 0
      ((outerRule n).requests (outerRule n).initial xs),
      (∑ i, (P i).cost) ≤ (outerRule n).cost (outerRule n).initial xs + (outerGeometry n).B := by
  obtain ⟨P, hP⟩ := outer_rule_certificate n xs hv
  let e := outerIndexEquivFin n
  refine ⟨fun i => P (e.symm i), ?_⟩
  have heq : (∑ i : Fin (2 ^ n), (P (e.symm i)).cost) = ∑ j, (P j).cost :=
    e.symm.sum_comp (fun j => (P j).cost)
  rw [heq]
  exact hP

/-- The manuscript's one-based set-size convention, including the exact support
and pending-request cardinalities. `hv` ranges over every legal finite history. -/
theorem set_chasing_prefix_bound_for_size (m : ℕ) (hm : 1 ≤ m) (xs : List ℕ)
    (hv : (outerRule (m - 1)).Valid (outerRule (m - 1)).initial xs) :
    (outerGeometry (m - 1)).Y.card = 2 ^ m ∧
    ((outerRule (m - 1)).ask ((outerRule (m - 1)).run (outerRule (m - 1)).initial xs)).card = m ∧
    ∃ P : Fin (2 ^ (m - 1)) → SetTrace (outerGeometry (m - 1)).Y 0
      ((outerRule (m - 1)).requests (outerRule (m - 1)).initial xs),
      (∑ i, (P i).cost) ≤
        (outerRule (m - 1)).cost (outerRule (m - 1)).initial xs + (outerGeometry (m - 1)).B := by
  refine ⟨?_, ?_, set_chasing_prefix_bound (m - 1) xs hv⟩
  · rw [outer_support_card, Nat.sub_add_cancel hm]
  · rw [(outerRule (m - 1)).ask_card, Nat.sub_add_cancel hm]

end GeneralizedKServer.TowerLowerBound

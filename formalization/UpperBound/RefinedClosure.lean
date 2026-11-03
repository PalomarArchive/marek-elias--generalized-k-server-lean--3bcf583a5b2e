module

public import UpperBound.RefinedTransfer
public import UpperBound.DeterministicReplay
public import UpperBound.FiniteActionCompactness
public import UpperBound.ActionPolicy

/-! # Prior removal, deterministic replay and strict finite-metric competitiveness

The finite minimax columns contain only partial-standard words. All policies
remain total legal policies on the original request type. Finite-action
compactness removes the horizon without an additive cost or a loss of factor.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.RefinedClosure
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
open RefinedParameters

abbrev Word (X : Fin k → Type u) (N : ℕ) :=
  {w : CanonicalOffline.Word X k N // StandardHistory w.val}

theorem prior_policy (hk : 0 < k) (s : Config X) (N : ℕ)
    (P : FiniteLaw (Word X N)) : ∃ A : HorizonAlg s k N,
      P.expect (fun w => A.cost w.val.val (by rw [w.val.property])) ≤
        C_B k * P.expect (fun w => optCost s w.val.val) := by
  let hist : Word X N → List (Request X k) := fun w => w.val.val
  have hlen : ∀ w, (hist w).length = N := fun w => w.val.property
  let Y : ℕ → Word X N → Config X := fun t w => CanonicalOffline.path s t w.val
  let supply := HistoryObservation.supply s P hist hlen Y
  have hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1 := HistoryObservation.supply_service s P hist hlen Y
  let A := RefinedTransfer.online hk s supply hs
  refine ⟨A.restrict N, ?_⟩
  have hb := RefinedTransfer.bayesian_online_cost hk s supply hs P
    (HistoryObservation.obs hist hlen) Y (HistoryObservation.refines hist hlen)
    (fun w => CanonicalOffline.initial s w.val) N hist hlen (fun w => w.property)
    (fun w hw n hn => HistoryObservation.supply_prefix s P hist hlen Y
      (fun w => CanonicalOffline.initial s w.val)
      (fun w _ h r hp => CanonicalOffline.service s w.val h r hp) w hw n hn)
  simpa only [OnlineAlg.restrict_cost, Y, CanonicalOffline.cost] using! hb

theorem exists_law (hk : 0 < k) (s : Config X) (N : ℕ) :
    ∃ P : FiniteLaw (HorizonAlg s k N), ∀ w : Word X N,
      P.expect (fun A => A.cost w.val.val (by rw [w.val.property])) ≤ C_B k * optCost s w.val.val := by
  let : Nonempty (HorizonAlg s k N) := ⟨(followRequests s).restrict N⟩
  let row (A : HorizonAlg s k N) (w : Word X N) : ℝ :=
    A.cost w.val.val (by rw [w.val.property]) - C_B k * optCost s w.val.val
  have hrow (q : FiniteLaw (Word X N)) : ∃ A, q.expect (row A) ≤ 0 := by
    obtain ⟨A, hA⟩ := prior_policy hk s N q
    refine ⟨A, ?_⟩
    change q.expect (fun w => A.cost w.val.val _ - C_B k * optCost s w.val.val) ≤ 0
    rw [FiniteLaw.expect_sub, FiniteLaw.expect_mul]
    linarith
  obtain ⟨P, hP⟩ := FiniteMinimax.exists_law row hrow
  refine ⟨P, fun w => ?_⟩
  have h := hP w
  change P.expect (fun A => A.cost w.val.val _ - C_B k * optCost s w.val.val) ≤ 0 at h
  rw [FiniteLaw.expect_sub, FiniteLaw.expect_const] at h
  linarith

def law (hk : 0 < k) (s : Config X) (N : ℕ) : FiniteLaw (HorizonAlg s k N) :=
  (exists_law hk s N).choose

theorem law_bound (hk : 0 < k) (s : Config X) (N : ℕ)
    (hist : List (Request X k)) (hstd : StandardHistory hist) (hlen : hist.length ≤ N) :
    (law hk s N).expect (fun A => algCost A.extend hist) ≤ C_B k * optCost s hist := by
  have hP := (exists_law hk s N).choose_spec
  change ∀ w, (law hk s N).expect _ ≤ _ at hP
  rcases List.eq_nil_or_concat hist with rfl | ⟨h, r, rfl⟩
  · simp only [algCost, historyCost_nil, FiniteLaw.expect_const, optCost_nil, mul_zero, le_refl]
  · simp only [List.concat_eq_append] at hlen hstd ⊢
    have hr : PartialStandard r.options := hstd r (by simp)
    let w : Word X N := ⟨⟨(h ++ [r]) ++ List.replicate (N - (h ++ [r]).length) r, by
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen ⊢
      omega⟩, hstd.append (StandardHistory.replicate hr _)⟩
    have hcost := (law hk s N).expect_mono (fun A =>
      algCost_prefix A.extend (h ++ [r]) (List.replicate (N - (h ++ [r]).length) r))
    have hb := hP w
    have hopt : optCost s w.val.val = optCost s (h ++ [r]) := optCost_padLast s h r _
    exact hcost.trans (by simpa only [HorizonAlg.cost, hopt] using! hb)

def replay {N : ℕ} (hk : 0 < k) (s : Config X) (P : FiniteLaw (HorizonAlg s k N)) : OnlineAlg s k :=
  RefinedTransfer.online hk s (DeterministicReplay.supply s P) (DeterministicReplay.service s P)

theorem replay_cost {N : ℕ} (hk : 0 < k) (s : Config X) (P : FiniteLaw (HorizonAlg s k N))
    (hist : List (Request X k)) (hstd : StandardHistory hist) :
    algCost (replay hk s P) hist ≤ C_L k * P.expect (fun A => algCost A.extend hist) :=
  RefinedTransfer.deterministic_online_cost hk s _ (DeterministicReplay.service s P) P
    (fun n A => A.extend.pos (hist.take n)) (fun A => A.extend.initial) hist hstd (fun _ _ => rfl)

theorem horizon_bound (hk : 0 < k) (s : Config X) (N : ℕ)
    (hist : List (Request X k)) (hstd : StandardHistory hist) (hlen : hist.length ≤ N) :
    algCost (replay hk s (law hk s N)) hist ≤ C_H k * optCost s hist := by
  exact (replay_cost hk s _ hist hstd).trans (by
    rw [C_H, mul_assoc]
    exact mul_le_mul_of_nonneg_left (law_bound hk s N hist hstd hlen) (C_L_nonneg k))

/-- One lazy causal policy, fixed before the horizon and the request history. -/
theorem finite_competitive (hk : 0 < k) (s : Config X) :
    ∃ A : OnlineAlg s k, IsLazy A ∧ ∀ hist : List (Request X k), StandardHistory hist →
      ∀ tr : Trace hist, algCost A hist ≤ (factor k : ℝ) * tr.cost s := by
  let I := {hist : List (Request X k) // StandardHistory hist}
  let Q (hist : I) (a : List (Request X k) → Fin k) : Prop :=
    algCost (ActionPolicy.algorithm s a) hist.val ≤ C_H k * optCost s hist.val
  have hlocal (i : I) : ∃ S : Finset (List (Request X k)), ∀ a b : List (Request X k) → Fin k,
      (∀ h ∈ S, a h = b h) → (Q i a ↔ Q i b) := by
    refine ⟨ActionPolicy.coordinates i.val, ?_⟩
    intro a b hab
    dsimp [Q]
    rw [ActionPolicy.cost_congr s a b i.val hab]
  have hfinite (S : Finset I) : ∃ a : List (Request X k) → Fin k, ∀ i ∈ S, Q i a := by
    let N := S.sup (fun i => i.val.length)
    let A := replay hk s (law hk s N)
    refine ⟨ActionPolicy.encode hk (lazify A) (lazify_isLazy A), ?_⟩
    intro i hi
    change algCost (ActionPolicy.algorithm s _) i.val ≤ _
    rw [ActionPolicy.cost_encode]
    exact (lazify_cost_le A i.val).trans (horizon_bound hk s N i.val i.property (Finset.le_sup (f := fun i : I => i.val.length) hi))
  obtain ⟨a, ha⟩ := FiniteActionCompactness.exists_assignment Q hlocal hfinite
  refine ⟨ActionPolicy.algorithm s a, ActionPolicy.algorithm_lazy s a, ?_⟩
  intro hist hstd tr
  have h := ha ⟨hist, hstd⟩
  exact h.trans ((mul_le_mul_of_nonneg_right (C_H_le_factor k) (optCost_nonneg s hist)).trans
    (mul_le_mul_of_nonneg_left (optCost_le_trace s tr) (Nat.cast_nonneg _)))

end GeneralizedKServer.UpperBound.RefinedClosure

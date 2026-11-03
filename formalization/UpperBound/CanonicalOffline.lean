module

public import UpperBound.HistoryObservation

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Canonical original-server optima on complete finite words -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

def Trace.natural {σ : List (Request X D)} (tr : Trace σ) (s : Config X) : ℕ → Config X :=
  FiniteTime.extend (tr.vertices s)

omit [∀ i, MetricSpace (X i)] in
@[simp] theorem Trace.natural_zero {σ : List (Request X D)} (tr : Trace σ) (s : Config X) :
    tr.natural s 0 = s := by simp [Trace.natural, FiniteTime.extend]

theorem Trace.natural_cost {σ : List (Request X D)} (tr : Trace σ) (s : Config X) :
    TransferGeometry.movement (tr.natural s) σ.length = tr.cost s := by
  change (∑ t ∈ Finset.range σ.length, d1 (FiniteTime.extend (tr.vertices s) t)
    (FiniteTime.extend (tr.vertices s) (t + 1))) = _
  rw [FiniteTime.movement, tr.cost_eq_sum s]

omit [∀ i, MetricSpace (X i)] in
theorem Trace.natural_serves_prefix {σ : List (Request X D)} (tr : Trace σ) (s : Config X)
    (h : List (Request X D)) (r : Request X D) (hpre : (h ++ [r]).IsPrefix σ) :
    Serves (tr.natural s (h.length + 1)) r.options := by
  obtain ⟨tail, rfl⟩ := hpre
  let j : Fin ((h ++ [r]) ++ tail).length := ⟨h.length, by simp only [List.length_append, List.length_singleton]; omega⟩
  change Serves (FiniteTime.extend (tr.vertices s) j.succ.val) r.options
  rw [FiniteTime.extend_fin]
  have hr : (((h ++ [r]) ++ tail).get j) = r := by
    simp [j, List.get_eq_getElem]
  simpa only [hr] using! tr.vertices_legal s j

namespace CanonicalOffline
variable [∀ i, Fintype (X i)]

abbrev Word (X : Fin k → Type u) (D N : ℕ) := List.Vector (Request X D) N

def trace (s : Config X) {N : ℕ} (w : Word X D N) : Trace w.val := (optCost_attained s w.val).choose

theorem trace_cost (s : Config X) {N : ℕ} (w : Word X D N) : (trace s w).cost s = optCost s w.val :=
  (optCost_attained s w.val).choose_spec.symm

def path (s : Config X) {N : ℕ} (n : ℕ) (w : Word X D N) : Config X := (trace s w).natural s n

theorem initial (s : Config X) {N : ℕ} (w : Word X D N) : path s 0 w = s := Trace.natural_zero _ _

theorem service (s : Config X) {N : ℕ} (w : Word X D N) (h : List (Request X D)) (r : Request X D)
    (hpre : (h ++ [r]).IsPrefix w.val) : Serves (path s (h.length + 1) w) r.options :=
  (trace s w).natural_serves_prefix s h r hpre

theorem cost (s : Config X) {N : ℕ} (w : Word X D N) :
    TransferGeometry.movement (fun n => path s n w) N = optCost s w.val := by
  rw [← trace_cost s w]
  have hh := (trace s w).natural_cost s
  simpa only [w.property] using! hh

theorem prior_policy (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (P : FiniteLaw (Word X D N)) : ∃ A : HorizonAlg s D N,
      P.expect (fun w => A.cost w.val (by rw [w.property])) ≤ Constants.C_B k D * P.expect (fun w => optCost s w.val) := by
  let hist : Word X D N → List (Request X D) := fun w => w.val
  have hlen : ∀ w, (hist w).length = N := fun w => w.property
  let supply := HistoryObservation.supply s P hist hlen (path s)
  have hs : ∀ h r, servingMass (supply (h ++ [r])) r = 1 := HistoryObservation.supply_service s P hist hlen (path s)
  let A := BaselineTransfer.online hD s supply hs
  refine ⟨A.restrict N, ?_⟩
  have hb := BaselineTransfer.bayesian_online_cost hk hD s supply hs P
    (HistoryObservation.obs hist hlen) (path s) (HistoryObservation.refines hist hlen)
    (initial s) N hist hlen (fun w hw n hn => HistoryObservation.supply_prefix s P hist hlen (path s)
      (initial s) (fun w _ h r hp => service s w h r hp) w hw n hn)
  simpa only [OnlineAlg.restrict_cost, cost] using! hb

end CanonicalOffline
end GeneralizedKServer.UpperBound

module

public import Mathlib

/-! # Deterministic generalized k-server: tower lower bound and strict upper bound

Each of k named servers moves in its own metric space. A tuple request is served
when at least one server reaches its requested coordinate. Movement is summed
over coordinates. Policies depend only on the finite request history.

The lower theorem forbids every ratio below tower(k), even with an arbitrary
additive constant, on k real lines starting at zero (k ≥ 3).
The original upper theorem gives a lazy deterministic policy for arbitrary metric spaces,
positive movement weights and prescribed start (k > 0), with the explicit
factor fsc(k), no additive term and no horizon input. Its comparison paths use
the original servers. The finite path formulation quantifies over every feasible
offline path, so no assertion of computability or rational extraction is made.

The refined upper theorem gives the factor tower(k+4) for k ≥ 2, with the
same arbitrary-space, positive-weight, prescribed-start and strict semantics.

All definitions below are explicit, independent of the proof library. Only the
three advertised theorems contain intentional holes. Solution imports their proofs.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

abbrev Config (k : ℕ) := Fin k → ℝ

abbrev Request (k : ℕ) := Config k

def zeroConfig (k : ℕ) : Config k := 0

def d1 {k : ℕ} (x y : Config k) : ℝ := ∑ i, |x i - y i|

def Serves {k : ℕ} (x : Config k) (r : Request k) : Prop := ∃ i, x i = r i

structure OnlineAlg (k : ℕ) where
  pos : List (Request k) → Config k
  initial : pos [] = zeroConfig k
  legal : ∀ hist r, Serves (pos (hist ++ [r])) r

@[ext] structure Trace {k : ℕ} (σ : List (Request k)) where
  pos : Fin (σ.length + 1) → Config k

def Trace.cost {k : ℕ} {σ : List (Request k)} (P : Trace σ) : ℝ :=
  ∑ t : Fin σ.length, d1 (P.pos t.castSucc) (P.pos t.succ)

def Trace.Feasible {k : ℕ} {σ : List (Request k)} (P : Trace σ) : Prop :=
  P.pos 0 = zeroConfig k ∧ ∀ t : Fin σ.length, Serves (P.pos t.succ) (σ.get t)

def historyCost {k : ℕ} (pos : List (Request k) → Config k)
    (σ : List (Request k)) : ℝ :=
  ∑ t ∈ Finset.range σ.length, d1 (pos (σ.take t)) (pos (σ.take (t + 1)))

def algCost {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) : ℝ :=
  historyCost A.pos σ

def Competitive {k : ℕ} (A : OnlineAlg k) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ (σ : List (Request k)) (P : Trace σ),
    P.Feasible → algCost A σ ≤ c * P.cost + β

def tower : ℕ → ℕ := Nat.rec 1 (fun _ t => Nat.pow 2 t)

theorem full_line_tower_lower_bound (k : ℕ) (hk : 3 ≤ k) (A : OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (tower k : ℝ)) : ¬ Competitive A c := by
  sorry

end GeneralizedKServer.TowerLowerBound

namespace GeneralizedKServer.UpperBound
universe u
variable {k D : ℕ} {X : Fin k → Type u}

abbrev Config (X : Fin k → Type u) := (i : Fin k) → X i

abbrev Cross (X : Fin k → Type u) := Finset (Sigma X)

structure Request (X : Fin k → Type u) (D : ℕ) where
  options : Cross X
  nonempty : options.Nonempty
  card_le : options.card ≤ D

def Serves (x : Config X) (R : Cross X) : Prop :=
  ∃ p ∈ R, x p.1 = p.2

@[ext] structure Trace (σ : List (Request X D)) where
  path : List (Config X)
  legal : List.Forall₂ (fun x r => Serves x r.options) path σ

def tupleCross (r : Config X) : Cross X :=
  Finset.univ.map ⟨fun i => ⟨i, r i⟩, fun _ _ h => congrArg Sigma.fst h⟩

@[simp] theorem tupleCross_card (r : Config X) : (tupleCross r).card = k := by
  simp [tupleCross]

theorem tupleCross_nonempty (hk : 0 < k) (r : Config X) : (tupleCross r).Nonempty := by
  exact ⟨⟨⟨0, hk⟩, r ⟨0, hk⟩⟩, Finset.mem_map.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩⟩

def tupleRequest (hk : 0 < k) (r : Config X) : Request X k :=
  ⟨tupleCross r, tupleCross_nonempty hk r, by simp⟩

variable [inst : ∀ i, MetricSpace (X i)]

def weightedD1 (w : Fin k → ℝ) (x y : Config X) : ℝ := ∑ i, w i * dist (x i) (y i)

def weightedTravelCost (w : Fin k → ℝ) (s : Config X) : List (Config X) → ℝ
  | [] => 0
  | x :: xs => weightedD1 w s x + weightedTravelCost w x xs

namespace Constants

def nextBound (D : ℕ) (bs : List ℕ) : ℕ :=
  (D + bs.sum ^ 2) * 2 ^ ((bs.map (· + 1)).prod - 1) - bs.sum ^ 2

def bounds (D : ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun _ bs => nextBound D bs :: bs)

def H (k D : ℕ) : ℕ := ((bounds D k).map (· + 1)).prod

def F (k D : ℕ) : ℕ := H k D ^ H k D

end Constants

namespace BalancedProduct

def bound (k n : ℕ) : ℕ := (1 + 2 * (n / k)) ^ (k - n % k) * (3 + 2 * (n / k)) ^ (n % k)

end BalancedProduct

namespace BalancedParameters

def G (k D : ℕ) : ℕ := BalancedProduct.bound k (D * Constants.F k D)

def q (k D : ℕ) : ℕ := 6 * Constants.F k D * D + 1

def m (k D : ℕ) : ℕ := 2 * Constants.F k D * q k D * G k D

def M (k D : ℕ) : ℕ := 4 ^ q k D

def factor (k D : ℕ) : ℕ := 163840000 * M k D ^ 6 * k ^ 2 * 4 ^ k * m k D ^ 3

def fsc (k : ℕ) : ℕ := factor k k

end BalancedParameters

theorem fsc_standard_weighted (hk : 0 < k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest hk))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (BalancedParameters.fsc k : ℝ) * weightedTravelCost w s P.path := by
  sorry

theorem refined_tower_standard_weighted (hk : 2 ≤ k)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (s : Config X) :
    ∃ a : List (Config X) → Config X,
      a [] = s ∧
      (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
      (∀ hist r,
        ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
        ((¬ ∃ i, a hist i = r i) → ∃ i, a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
      ∀ (σ : List (Config X)) (P : Trace (σ.map (tupleRequest (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)))),
        (∑ t ∈ Finset.range σ.length, ∑ i, w i * dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤
          (TowerLowerBound.tower (k + 4) : ℝ) * weightedTravelCost w s P.path := by
  sorry

end GeneralizedKServer.UpperBound

module

public import UpperBound.TransferGeometry
public import UpperBound.TransferConstants

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A single law-only physical rule through moving representatives

The selector is a parameter already constructed by checkpoint 4. This lets both
conversion passes, and later parameter refinements, use the same transition.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

instance TrackerWeights.instNeZeroM (θ : ℝ) : NeZero (TrackerWeights.M θ) := ⟨(TrackerWeights.M_pos θ).ne'⟩

namespace FiniteLaw
theorem map_const {A B : Type*} [Fintype A] [Fintype B] (p : FiniteLaw A) (b : B) :
    p.map (fun _ => b) = pure b := by
  apply ext_expect
  intro f
  simp only [expect_map, expect_const, expect_pure]
end FiniteLaw

namespace MovingConverter
open MovingPools
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ}

abbrev Targets (X : Fin k → Type u) [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)] (θ : ℝ) :=
  CodedProcess.Targets X (TrackerWeights.M θ)

def pools (hθ : 0 < θ) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) : Pool X (TrackerWeights.M θ) :=
  fun i => PosteriorTracker.pools hθ (x₀ i) (fun t => (μ t).map (fun x => x i)) n

theorem pools_initial (hθ : 0 < θ) (x₀ : Config X) (μ : ℕ → JointLaw X) (i : Fin k) (a b : Fin (TrackerWeights.M θ)) :
    pools hθ x₀ μ 0 i a = pools hθ x₀ μ 0 i b := rfl

theorem pools_covers (hθ : 0 < θ) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) (i : Fin k) (y : X i)
    (hy : θ ≤ ((μ (n + 1)).map (fun x => x i)) y) : ∃ j, pools hθ x₀ μ (n + 1) i j = y :=
  PosteriorTracker.pools_covers hθ (x₀ i) _ n y hy

def auxLaw (hθ : 0 < θ) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) : JointLaw (Targets X θ) :=
  codedLaw (pools hθ x₀ μ n) (fun i => QuantizedPools.encode (fun t => pools hθ x₀ μ t i) n) (μ n)

def zero : Config (Targets X θ) := fun _ => QuantizedPools.zeroTarget

theorem auxLaw_initial (hθ : 0 < θ) (x₀ : Config X) (μ : ℕ → JointLaw X) :
    auxLaw hθ x₀ μ 0 = FiniteLaw.pure zero := by
  unfold auxLaw codedLaw
  have he : encodeConfig (fun i => QuantizedPools.encode (fun t => pools hθ x₀ μ t i) 0) =
      fun _ => (zero : Config (Targets X θ)) := by
    funext x i
    exact QuantizedPools.encode_initial _ _
  rw [he, FiniteLaw.map_const]

theorem pools_causal (hθ : 0 < θ) (x₀ : Config X) (μ ν : ℕ → JointLaw X) (n : ℕ)
    (h : ∀ t ≤ n, μ t = ν t) : pools hθ x₀ μ n = pools hθ x₀ ν n := by
  funext i
  exact PosteriorTracker.pools_causal hθ (x₀ i) _ _ n (fun t ht => congrArg (fun p => p.map (fun x => x i)) (h t ht))

theorem auxLaw_causal (hθ : 0 < θ) (x₀ : Config X) (μ ν : ℕ → JointLaw X) (n : ℕ)
    (h : ∀ t ≤ n, μ t = ν t) : auxLaw hθ x₀ μ n = auxLaw hθ x₀ ν n := by
  have he (i : Fin k) : QuantizedPools.encode (fun t => pools hθ x₀ μ t i) n =
      QuantizedPools.encode (fun t => pools hθ x₀ ν t i) n := by
    funext x
    apply QuantizedPools.encode_causal
    intro t ht
    exact congrFun (pools_causal hθ x₀ μ ν t (fun a ha => h a (ha.trans ht))) i
  unfold auxLaw
  rw [pools_causal hθ x₀ μ ν n h, h n le_rfl]
  simp only [he]

variable {S : DyadicScales (Targets X θ)} {m : ℕ} {ε : ℝ}

def position (F : Moments.SelectorMap S m D ε) (hθ : 0 < θ) (x₀ : Config X)
    (μ : ℕ → JointLaw X) (n : ℕ) : Config X :=
  TransferGeometry.decode (pools hθ x₀ μ) n (Moments.position F zero (auxLaw hθ x₀ μ) n)

theorem position_initial (F : Moments.SelectorMap S m D ε) (hθ : 0 < θ) (x₀ : Config X)
    (μ : ℕ → JointLaw X) : position F hθ x₀ μ 0 = x₀ := by
  funext i
  rfl

theorem position_causal (F : Moments.SelectorMap S m D ε) (hθ : 0 < θ) (x₀ : Config X)
    (μ ν : ℕ → JointLaw X) (n : ℕ) (h : ∀ t ≤ n, μ t = ν t) :
    position F hθ x₀ μ n = position F hθ x₀ ν n := by
  have he : Moments.position F zero (auxLaw hθ x₀ μ) n = Moments.position F zero (auxLaw hθ x₀ ν) n := by
    apply congrArg F
    exact Features.states_congr _ _ _ _ _ n
      (fun t ht => auxLaw_causal hθ x₀ μ ν t (fun a ha => h a (ha.trans ht)))
  unfold position
  rw [he]
  funext i
  apply QuantizedPools.decode_causal
  intro t ht
  exact congrFun (pools_causal hθ x₀ μ ν t (fun a ha => h a (ha.trans ht))) i

theorem position_service (F : Moments.FixedSelector S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hε : (D : ℝ) * θ ≤ ε) (x₀ : Config X) (μ : ℕ → JointLaw X) (n : ℕ) (r : Request X D)
    (hs : servingMass (μ (n + 1)) r = 1) : Serves (position F.toSelectorMap hθ x₀ μ (n + 1)) r.options := by
  let A := pools hθ x₀ μ
  let E := fun i => QuantizedPools.encode (fun t => A t i) (n + 1)
  have hc := coded_service (A (n + 1)) E (μ (n + 1)) r hθ.le (pools_covers hθ x₀ μ n) hs
  have hserv := Moments.position_service F hm zero (auxLaw hθ x₀ μ) n
    (codedCross (A (n + 1)) E r.options) ((codedCross_card _ _ _).trans r.card_le) (by
      change 1 - ε ≤ (codedLaw (A (n + 1)) E (μ (n + 1))).mass _
      linarith)
  apply serves_decode (A (n + 1)) E (fun i => QuantizedPools.decode (fun t => A t i) (n + 1))
    (fun i j => QuantizedPools.decode_encode _ (pools_initial hθ x₀ μ i) _ _ ⟨j, rfl⟩) r.options _ hserv

def online (F : Moments.FixedSelector S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hε : (D : ℝ) * θ ≤ ε) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) : OnlineAlg x₀ D where
  pos hist := position F.toSelectorMap hθ x₀ (fun t => supply (hist.take t)) hist.length
  initial := position_initial F.toSelectorMap hθ x₀ _
  legal hist r := by
    have hh := position_service F hm hθ hε x₀ (fun t => supply ((hist ++ [r]).take t)) hist.length r
      (by simpa only [List.take_of_length_le (show (hist ++ [r]).length ≤ hist.length + 1 by simp)] using! hs hist r)
    simpa only [List.length_append, List.length_singleton] using! hh

theorem online_prefix (F : Moments.FixedSelector S m D ε) (hm : 0 < m) (hθ : 0 < θ)
    (hε : (D : ℝ) * θ ≤ ε) (x₀ : Config X) (supply : List (Request X D) → JointLaw X)
    (hs : ∀ hist r, servingMass (supply (hist ++ [r])) r = 1) (hist : List (Request X D))
    (n : ℕ) (hn : n ≤ hist.length) : (online F hm hθ hε x₀ supply hs).pos (hist.take n) =
      position F.toSelectorMap hθ x₀ (fun t => supply (hist.take t)) n := by
  change position F.toSelectorMap hθ x₀ (fun t => supply ((hist.take n).take t)) (hist.take n).length = _
  rw [List.length_take, Nat.min_eq_left hn]
  apply position_causal
  intro t ht
  rw [List.take_take, Nat.min_eq_left ht]

end MovingConverter
end GeneralizedKServer.UpperBound

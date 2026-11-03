module

public import UpperBound.SupportBounds
import all AuditSupport

/-! # Deterministic tower-height refinement: checkpoint 2 audit

The exact-support theorem is quantified over every ambient dimension. The
recurrence, its initial values, the binomial dimension bound and the actual
expression constructors are checked independently of the new proof's notation.
-/

public section
noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.SupportAudit
universe u
variable {k : ℕ} {A : Fin k → Type u}

example {S : Finset (Flat A)} (h : StandardGenerated k S) (I : Finset (Fin k)) :
    (S.filter (fun f => f.support = I)).card ≤ SupportRecurrence.b I.card :=
  h.exact_support_count_le I

example {S : Finset (Flat A)} (h : StandardGenerated k S) (s : ℕ) (hs : s ≤ k) :
    Components.count Flat.dim S (k - s) ≤ k.choose s * SupportRecurrence.b s :=
  h.dimension_count_le s hs

example (r : ℕ) (hr : 0 < r) :
    SupportRecurrence.b r =
      (r + (∑ s ∈ Finset.Ico 1 r, r.choose s * SupportRecurrence.b s) ^ 2) *
      2 ^ ((∏ s ∈ Finset.Ico 1 r, (r.choose s * SupportRecurrence.b s + 1)) - 1) -
      (∑ s ∈ Finset.Ico 1 r, r.choose s * SupportRecurrence.b s) ^ 2 :=
  SupportRecurrence.recurrence_explicit hr

example : SupportRecurrence.b 1 = 1 := SupportRecurrence.b_one
example : SupportRecurrence.b 2 = 20 := SupportRecurrence.b_two
example : SupportRecurrence.b 3 = 3972 * 2 ^ 243 - 3969 := SupportRecurrence.b_three
example : SupportRecurrence.b 3 < 2 ^ 255 := SupportRecurrence.b_three_lt

-- The advertised class includes genuine standard tuple requests and pins.
example (r : Config A) : StandardGenerated k (Flat.cross (tupleCross r)) :=
  .leaf _ (PartialStandard.tuple r)
example (p : Sigma A) : StandardGenerated k (Flat.cross {p}) :=
  .leaf _ (PartialStandard.singleton p)
example : StandardGenerated k (Flat.cross (∅ : Cross A)) := .leaf _ PartialStandard.empty
example {S : Finset (Flat A)} (h : StandardGenerated k S) (I : Finset (Fin k)) :
    StandardGenerated k (Flat.core I S) := h.core I

-- The one-literal condition really excludes the original wider request class.
example : ¬ PartialStandard ({⟨(0 : Fin 1), 0⟩, ⟨0, 1⟩} : Cross (fun _ : Fin 1 => ℕ)) := by
  intro h
  have he : (⟨(0 : Fin 1), 0⟩ : Sigma (fun _ : Fin 1 => ℕ)) = ⟨0, 1⟩ :=
    h (by simp) (by simp) rfl
  simp at he

end GeneralizedKServer.UpperBound.SupportAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.StandardGenerated.exact_support_count_le,
    ``GeneralizedKServer.UpperBound.StandardGenerated.dimension_count_le,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.recurrence_explicit]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.StandardGenerated.support_bound,
    ``GeneralizedKServer.UpperBound.Flat.core_count_le,
    ``GeneralizedKServer.UpperBound.Flat.core_cross_card_le,
    ``GeneralizedKServer.UpperBound.PartialStandard.filter_card_le,
    ``GeneralizedKServer.UpperBound.Flat.core_inter,
    ``GeneralizedKServer.UpperBound.Flat.core_image,
    ``GeneralizedKServer.UpperBound.Flat.rank_le_of_covers,
    ``GeneralizedKServer.UpperBound.Flat.inter_count_le,
    ``GeneralizedKServer.UpperBound.Flat.inter_count_le_of_above_eq_left,
    ``GeneralizedKServer.UpperBound.Profile.rank_injective,
    ``GeneralizedKServer.UpperBound.RankDerivation.bound,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.b_eq_rankBound,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.C_eq_sum,
    ``GeneralizedKServer.UpperBound.SupportRecurrence.P_eq_prod]
  for name in required do
    unless state.visited.contains name do
      throwError "Support-wise construction dependency missing: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Support-wise axiom audit failed: {forbidden}"
  logInfo m!"Support-wise checkpoint 2 audit passed: {required.size} required ingredients; axioms {state.axioms}."

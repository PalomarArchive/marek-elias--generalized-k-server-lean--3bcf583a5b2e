module

public import UpperBound.CoreRestriction
import all AuditSupport

/-! # Deterministic tower-height refinement: checkpoint 1 audit

Literal statements pin the semantic fiber condition, surjective-image identity,
canonical-component correspondence and leaf behavior. The dependency audit
requires the infinite-alphabet generic-point argument and the actual restriction
bijection. The full upper namespace axiom scan also includes these modules.
-/

public section
noncomputable section
namespace GeneralizedKServer.UpperBound.CoreAudit
open Flat
universe u v
variable {k : ℕ} {A : Fin k → Type u} {B : Fin k → Type v}

example [∀ i, Infinite (A i)] (I : Finset (Fin k)) (S : Finset (Flat A)) (x : Config A) :
    x ∈ Flat.unionCarrier (Flat.core I S) ↔
      ∀ y : Config A, (∀ i ∈ I, y i = x i) → y ∈ Flat.unionCarrier S :=
  Flat.core_carrier I S x

example (I : Finset (Fin k)) (S T : Finset (Flat A)) :
    Flat.core I (Flat.inter S T) = Flat.inter (Flat.core I S) (Flat.core I T) :=
  Flat.core_inter I S T

example [∀ i, Infinite (A i)] [∀ i, Infinite (B i)]
    (I : Finset (Fin k)) (q : ∀ i, A i → B i) (hq : ∀ i, Function.Surjective (q i))
    (S : Finset (Flat A)) (y : Config B) :
    (∀ y' : Config B, (∀ i ∈ I, y' i = y i) →
      y' ∈ (fun x : Config A => fun i => q i (x i)) '' Flat.unionCarrier S) ↔
    ∃ x : Config A, (fun i => q i (x i)) = y ∧
      ∀ x' : Config A, (∀ i ∈ I, x' i = x i) → x' ∈ Flat.unionCarrier S :=
  Flat.core_fiber_image I q hq S y

example (I : Finset (Fin k)) (S : Finset (Flat A)) (hS : Components.Antichain S) :
    Components.Antichain (Flat.restrictedCore I S) ∧
      Components.count Flat.dim (Flat.restrictedCore I S) 0 =
        (S.filter (fun f => f.support = I)).card :=
  ⟨Flat.restrictedCore_antichain I hS, Flat.restrictedCore_point_count I S⟩

example (I : Finset (Fin k)) (R : Cross A) :
    Flat.core I (Flat.cross R) = Flat.cross (R.filter (fun p => p.1 ∈ I)) :=
  Flat.core_cross I R

-- Empty coordinates and empty relations are included, not excluded by hidden
-- nonemptiness hypotheses. On no coordinates there is exactly one full flat.
example (S : Finset (Flat A)) : Flat.core Finset.univ S = S := Flat.core_univ S
example (I : Finset (Fin k)) : Flat.core I (∅ : Finset (Flat A)) = ∅ := Flat.core_empty I
example (S : Finset (Flat A)) :
    Components.count Flat.dim (Flat.restrictedCore ∅ S) 0 =
      (S.filter (fun f => f.support = ∅)).card := Flat.restrictedCore_point_count ∅ S

end GeneralizedKServer.UpperBound.CoreAudit

open Lean Elab Command in
run_cmd do
  let endpoints := #[``GeneralizedKServer.UpperBound.Flat.core_fiber_image,
    ``GeneralizedKServer.UpperBound.Flat.core_inter,
    ``GeneralizedKServer.UpperBound.Flat.core_cross,
    ``GeneralizedKServer.UpperBound.Flat.restrictedCore_point_count]
  let (_, state) ← liftCoreM <| (endpoints.forM ProjectAudit.collect).run {}
  let required := #[``GeneralizedKServer.UpperBound.Flat.exists_generic_point,
    ``GeneralizedKServer.UpperBound.Flat.carrier_subset_union_iff,
    ``GeneralizedKServer.UpperBound.Components.canonical_filter_upward,
    ``GeneralizedKServer.UpperBound.Flat.core_canonical,
    ``GeneralizedKServer.UpperBound.Flat.core_intersections,
    ``GeneralizedKServer.UpperBound.Flat.core_image,
    ``GeneralizedKServer.UpperBound.Flat.image_carrier,
    ``GeneralizedKServer.UpperBound.Flat.restrictCoreFlat_dim_zero_iff,
    ``GeneralizedKServer.UpperBound.Flat.restrictCoreFlat_injective]
  for name in required do
    unless state.visited.contains name do
      throwError "Coordinate-core construction dependency missing: {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Coordinate-core axiom audit failed: {forbidden}"
  logInfo m!"Coordinate-core checkpoint 1 audit passed: {required.size} required ingredients; axioms {state.axioms}."

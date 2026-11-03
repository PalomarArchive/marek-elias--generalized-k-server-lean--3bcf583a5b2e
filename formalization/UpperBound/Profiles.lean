module

public import UpperBound.FlatOperations
public import UpperBound.ProfileRank
public import UpperBound.ProfileInduction

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Uniform component bounds for generated relations (Lemma 3.4)

The expression relation allows changing alphabets at image nodes. All estimates
are proved from the concrete flat operations; `RankDerivation` is constructed,
not supplied as a hypothesis.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u
variable {k : ℕ} {A : Fin k → Type u}

namespace Flat

def Proper (S : Finset (Flat A)) : Prop := ∀ f ∈ S, f.dim < k
abbrev count (S : Finset (Flat A)) : ℕ → ℕ := Components.count dim S

def universal : Flat A := ⟨fun _ => none⟩

@[simp] theorem universal_carrier : (universal : Flat A).carrier = Set.univ := by
  ext x
  simp [carrier, universal]

@[simp] theorem universal_dim : (universal : Flat A).dim = k := by
  simp [dim, free, universal]

/-- Over infinite alphabets the syntactic properness invariant is semantic. -/
theorem proper_carrier_ne_univ [∀ i, Infinite (A i)] {S : Finset (Flat A)} (hS : Proper S) :
    unionCarrier S ≠ Set.univ := by
  intro he
  have hs : (universal : Flat A).carrier ⊆ unionCarrier S := by rw [he]; exact Set.subset_univ _
  obtain ⟨f, hf, huf⟩ := (carrier_subset_union_iff universal S).mp hs
  have hd : k ≤ f.dim := by simpa using! dim_mono huf
  exact (not_le_of_gt (hS f hf)) hd

theorem count_zero {S : Finset (Flat A)} (hS : Proper S) {e : ℕ} (he : k ≤ e) : count S e = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hfS, hfe⟩ := Finset.mem_filter.mp hf
  have := hS f hfS
  omega

theorem rank_le_of_covers {S T : Finset (Flat A)} (hS : Components.Antichain S)
    (hT : Proper T) (hST : Components.Covers S T) (bs : List ℕ) (start : ℕ)
    (hlen : k ≤ start + bs.length) (hb : Profile.Bounded bs (fun j => count S (start + j))) :
    Profile.rank bs (fun j => count S (start + j)) ≤ Profile.rank bs (fun j => count T (start + j)) := by
  by_cases he : S = T
  · subst T; rfl
  obtain ⟨e, he, hhigh⟩ := Components.exists_last_difference dim dim_lt_of_lt hS hST he
  have hek : e < k := by
    by_contra hn
    have hz := count_zero hT (show k ≤ e by omega)
    change count S e < count T e at he
    omega
  by_cases hstart : start ≤ e
  · apply le_of_lt
    apply Profile.rank_lt_of_last hb (d := e - start) (by omega)
    · simpa only [Nat.add_sub_of_le hstart] using! he
    · intro j hj hj'
      exact congrArg Finset.card (hhigh (start + j) (by omega))
  · apply le_of_eq
    apply Profile.rank_congr
    intro j hj
    exact congrArg Finset.card (hhigh (start + j) (by omega))

theorem rank_lt_of_covers {S T : Finset (Flat A)} (hS : Components.Antichain S)
    (hT : Proper T) (hST : Components.Covers S T) (hne : S ≠ T) (bs : List ℕ)
    (hlen : k = bs.length) (hb : Profile.Bounded bs (count S)) :
    Profile.rank bs (count S) < Profile.rank bs (count T) := by
  obtain ⟨e, he, hhigh⟩ := Components.exists_last_difference dim dim_lt_of_lt hS hST hne
  have hek : e < k := by
    by_contra hn
    have hz := count_zero hT (show k ≤ e by omega)
    change count S e < count T e at he
    omega
  exact Profile.rank_lt_of_last hb (by omega) he (fun j hj _ => congrArg Finset.card (hhigh j hj))

theorem above_card_le {S : Finset (Flat A)} (hS : Proper S) (bs : List ℕ) (d : ℕ)
    (hlen : k ≤ d + 1 + bs.length) (hb : Profile.Bounded bs (fun j => count S (d + 1 + j))) :
    (Components.above dim S d).card ≤ bs.sum := by
  let layers : Fin bs.length → Finset (Flat A) := fun j => Components.layer dim S (d + 1 + j)
  have hsub : Components.above dim S d ⊆ Finset.univ.biUnion layers := by
    intro f hf
    obtain ⟨hfS, hdf⟩ := Finset.mem_filter.mp hf
    have hfk := hS f hfS
    let j : Fin bs.length := ⟨dim f - (d + 1), by omega⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfS, by dsimp [j]; omega⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion layers).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin bs.length, (layers j).card := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin bs.length, bs[j] := Finset.sum_le_sum (fun j _ => hb j j.isLt)
    _ = bs.sum := by rw [← List.sum_ofFn]; simp

end Flat

/-- The base case is slightly more general than request crosses: any at most
`D` proper components. Actual crosses are constructed in `Hierarchy`. -/
inductive Generated (k D : ℕ) : {A : Fin k → Type u} → Finset (Flat A) → Prop
  | leaf {A : Fin k → Type u} (S : Finset (Flat A)) (anti : Components.Antichain S)
      (proper : Flat.Proper S) (small : S.card ≤ D) : Generated k D S
  | inter {A : Fin k → Type u} {S T : Finset (Flat A)}
      (left : Generated k D S) (right : Generated k D T) : Generated k D (Flat.inter S T)
  | image {A B : Fin k → Type u} {S : Finset (Flat A)} (q : ∀ i, A i → B i)
      (surj : ∀ i, Function.Surjective (q i)) (input : Generated k D S) : Generated k D (Flat.image q S)

namespace Generated
variable {D : ℕ}

theorem antichain {S : Finset (Flat A)} (h : Generated k D S) : Components.Antichain S := by
  cases h with
  | leaf S ha hp hc => exact ha
  | inter left right => exact Components.canonical_antichain _
  | image q hs input => exact Components.canonical_antichain _

theorem proper {S : Finset (Flat A)} (h : Generated k D S) : Flat.Proper S := by
  induction h with
  | leaf S ha hp hc => exact hp
  | inter left right ihl ihr =>
    intro f hf
    obtain ⟨a, ha, hfa⟩ := Flat.inter_covers_left _ _ f hf
    exact (Flat.dim_mono hfa).trans_lt (ihl a ha)
  | image q hs input ih =>
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Components.canonical_subset _ hf)
    simpa using! ih a ha

/-- The descending induction, generalized to arbitrary tails of dimensions. -/
theorem bounded_tail (n : ℕ) :
    ∀ {A : Fin k → Type u} {S : Finset (Flat A)}, Generated k D S →
      ∀ d, k ≤ d + n → Profile.Bounded (Constants.bounds D n) (fun j => Flat.count S (d + j)) := by
  induction n with
  | zero => intro A S h d hd j hj; simp [Constants.bounds] at hj
  | succ n ih =>
    intro A S h d hd
    let bs := Constants.bounds D n
    have hlen : k ≤ d + 1 + bs.length := by simp [bs]; omega
    have tail {A : Fin k → Type u} {S : Finset (Flat A)} (h : Generated k D S) :
        Profile.Bounded bs (fun j => Flat.count S (d + 1 + j)) := ih h (d + 1) (by omega)
    have deriv {A : Fin k → Type u} {S : Finset (Flat A)} (h : Generated k D S) :
        RankDerivation D bs.sum (Profile.size bs)
          (Profile.rank bs (fun j => Flat.count S (d + 1 + j))) (Flat.count S d) := by
      induction h with
      | leaf S ha hp hc =>
        exact .leaf _ _ (Profile.rank_lt (tail (.leaf S ha hp hc))) ((Finset.card_filter_le _ _).trans hc)
      | @image A B S q hq input ih =>
        exact .image ih (Profile.rank_mono (fun j _ => Flat.image_count_le q S _)) (Flat.image_count_le q S d)
      | @inter A S T left right ihl ihr =>
        have whole := Generated.inter left right
        have hI := whole.antichain
        have hrS := Flat.rank_le_of_covers hI left.proper (Flat.inter_covers_left S T) bs (d + 1) hlen (tail whole)
        have hrT := Flat.rank_le_of_covers hI right.proper (Flat.inter_covers_right S T) bs (d + 1) hlen (tail whole)
        have eqCounts {V : Finset (Flat A)} (hv : Generated k D V)
            (he : Profile.rank bs (fun j => Flat.count (Flat.inter S T) (d + 1 + j)) =
              Profile.rank bs (fun j => Flat.count V (d + 1 + j))) :
            ∀ e, d < e → Flat.count (Flat.inter S T) e = Flat.count V e := by
          intro e he'
          by_cases hek : e < k
          · have hi := Profile.rank_injective (tail whole) (tail hv) he (e - (d + 1)) (by omega)
            simpa only [Nat.add_sub_of_le (show d + 1 ≤ e by omega)] using! hi
          · rw [Flat.count_zero whole.proper (by omega), Flat.count_zero hv.proper (by omega)]
        exact .inter ihl ihr hrS hrT
          (fun he => Flat.inter_count_le_of_above_eq_left S T d (eqCounts left he))
          (fun he => Flat.inter_count_le_of_above_eq_right S T d (eqCounts right he))
          (Flat.inter_count_le S T d bs.sum
            (Flat.above_card_le left.proper bs d hlen (tail left))
            (Flat.above_card_le right.proper bs d hlen (tail right)))
    intro j hj
    cases j with
    | zero =>
      have hh := (deriv h).bound.trans (rankBound_antitone D bs.sum (Profile.size bs) (Nat.zero_le _))
      simpa [Constants.bounds, bs, Constants.nextBound, rankBound, Profile.size] using! hh
    | succ j =>
      have hh := tail h j (by simpa [bs, Constants.bounds] using! hj)
      simpa [Constants.bounds, bs, Nat.add_assoc, Nat.add_comm 1] using! hh

theorem bounded {S : Finset (Flat A)} (h : Generated k D S) :
    Profile.Bounded (Constants.bounds D k) (Flat.count S) := by
  simpa only [Nat.zero_add] using! bounded_tail k h 0 (by omega)

theorem count_le {S : Finset (Flat A)} (h : Generated k D S) (d : Fin k) :
    Flat.count S d ≤ Constants.B k D d := by
  exact h.bounded d (by simp)

def rank (S : Finset (Flat A)) : ℕ := Profile.rank (Constants.bounds D k) (Flat.count S)

theorem rank_lt {S : Finset (Flat A)} (h : Generated k D S) : rank (D := D) S < Constants.H k D :=
  Profile.rank_lt h.bounded

theorem rank_image_le {S : Finset (Flat A)} {B : Fin k → Type u} (q : ∀ i, A i → B i) :
    rank (D := D) (Flat.image q S) ≤ rank (D := D) S :=
  Profile.rank_mono (fun j _ => Flat.image_count_le q S j)

theorem rank_strict {S T : Finset (Flat A)} (hS : Generated k D S) (hT : Generated k D T)
    (hc : Components.Covers S T) (hne : S ≠ T) : rank (D := D) S < rank (D := D) T :=
  Flat.rank_lt_of_covers hS.antichain hT.proper hc hne (Constants.bounds D k)
    (Constants.bounds_length D k).symm hS.bounded

/-- RF1 for represented sets, with the mixed-radix rank spelling out descending
lexicographic order of the dimension profile. -/
theorem rank_strict_of_subset [∀ i, Infinite (A i)] {S T : Finset (Flat A)}
    (hS : Generated k D S) (hT : Generated k D T)
    (h : Flat.unionCarrier S ⊂ Flat.unionCarrier T) :
    rank (D := D) S < rank (D := D) T :=
  rank_strict hS hT ((Flat.union_subset_iff S T).mp h.subset)
    (fun he => h.ne (congrArg Flat.unionCarrier he))

end Generated
end GeneralizedKServer.UpperBound

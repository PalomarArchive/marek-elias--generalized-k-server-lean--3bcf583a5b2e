module

public import TowerLowerBound.Digits
public import TowerLowerBound.Counts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Recursive finite labels, their fixed enumeration, and their dependent product
coordinates. All digit and helper indices are zero-based. -/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def Label : ℕ → Type
  | 0 => PUnit
  | d + 1 => Label d × Bits (N d)

instance labelFintype : (d : ℕ) → Fintype (Label d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d + 1 => by
      change Fintype (Label d × Bits (N d))
      letI := labelFintype d
      infer_instance

theorem label_card (d : ℕ) : Fintype.card (Label d) = N d := by
  induction d with
  | zero => simp [Label, N]
  | succ d ih =>
    change Fintype.card (Label d × Bits (N d)) = _
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ih, N]

/-- This equivalence is fixed globally, never reselected during an interaction. -/
def κ (d : ℕ) : Label d ≃ Fin (N d) := Fintype.equivFinOfCardEq (label_card d)

def labelCoord : {d : ℕ} → Label d → (i : Fin d) → Bits (N i.val)
  | 0, _, i => Fin.elim0 i
  | _ + 1, a, i =>
      Fin.lastCases (motive := fun j => Bits (N j.val)) a.2 (fun j => labelCoord a.1 j) i

@[simp] theorem labelCoord_last {d : ℕ} (a : Label (d + 1)) :
    labelCoord a (Fin.last d) = a.2 := by simp [labelCoord]

@[simp] theorem labelCoord_castSucc {d : ℕ} (a : Label (d + 1)) (i : Fin d) :
    labelCoord a i.castSucc = labelCoord a.1 i := by simp [labelCoord]

def labelOfCoords : {d : ℕ} → ((i : Fin d) → Bits (N i.val)) → Label d
  | 0, _ => PUnit.unit
  | d + 1, f => (labelOfCoords (fun i => f i.castSucc), f (Fin.last d))

@[simp] theorem labelCoord_ofCoords {d : ℕ} (f : (i : Fin d) → Bits (N i.val)) :
    labelCoord (labelOfCoords f) = f := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [labelOfCoords]
    · simpa only [labelOfCoords, labelCoord_castSucc] using! congrFun (ih (fun j => f j.castSucc)) j

@[simp] theorem labelOfCoords_coord {d : ℕ} (a : Label d) :
    labelOfCoords (labelCoord a) = a := by
  induction d with
  | zero => cases a; rfl
  | succ d ih =>
    change (labelOfCoords (fun i => labelCoord a i.castSucc), labelCoord a (Fin.last d)) = a
    simp only [labelCoord_castSucc, labelCoord_last]
    rw [ih]
    cases a
    rfl

def labelEquivCoords (d : ℕ) : Label d ≃ ((i : Fin d) → Bits (N i.val)) where
  toFun := labelCoord
  invFun := labelOfCoords
  left_inv := labelOfCoords_coord
  right_inv := labelCoord_ofCoords

theorem label_ext {d : ℕ} {a b : Label d}
    (h : ∀ i, labelCoord a i = labelCoord b i) : a = b :=
  (labelEquivCoords d).injective (funext h)

def labelZero (d : ℕ) : Label d := labelOfCoords (fun _ _ => false)

@[simp] theorem labelCoord_zero (d : ℕ) (i : Fin d) :
    labelCoord (labelZero d) i = fun _ => false := by simp [labelZero]

def labelRestrict {d : ℕ} (a : Label d) (m : ℕ) (hm : m ≤ d) : Label m :=
  labelOfCoords (fun i => labelCoord a (i.castLE hm))

@[simp] theorem labelCoord_restrict {d : ℕ} (a : Label d) (m : ℕ) (hm : m ≤ d) (i : Fin m) :
    labelCoord (labelRestrict a m hm) i = labelCoord a (i.castLE hm) := by
  simp [labelRestrict]

@[simp] theorem labelRestrict_self {d : ℕ} (a : Label d) :
    labelRestrict a d (le_refl d) = a := by
  apply label_ext
  intro i
  exact congrFun (labelCoord_ofCoords (fun j : Fin d => labelCoord a (j.castLE (le_refl d)))) i

theorem labelRestrict_succ {d m : ℕ} (a : Label (d + 1)) (hm : m ≤ d)
    (hm' : m ≤ d + 1) : labelRestrict a m hm' = labelRestrict a.1 m hm := by
  apply label_ext
  intro i
  simp only [labelCoord_restrict]
  change labelCoord a ((i.castLE hm).castSucc) = labelCoord a.1 (i.castLE hm)
  exact labelCoord_castSucc _ _

@[simp] theorem labelRestrict_lower {d : ℕ} (a : Label (d + 1)) :
    labelRestrict a d (Nat.le_succ d) = a.1 := by
  rw [labelRestrict_succ a (le_refl d), labelRestrict_self]

theorem labelRestrict_trans {d m n : ℕ} (a : Label d) (hm : m ≤ d) (hn : n ≤ m) :
    labelRestrict (labelRestrict a m hm) n hn = labelRestrict a n (hn.trans hm) := by
  apply label_ext
  intro i
  simp only [labelCoord_restrict]
  rfl

def labelUpdate {d : ℕ} (a : Label d) (i : Fin d) (x : Bits (N i.val)) : Label d :=
  labelOfCoords (Function.update (labelCoord a) i x)

@[simp] theorem labelCoord_update_same {d : ℕ} (a : Label d) (i : Fin d) (x : Bits (N i.val)) :
    labelCoord (labelUpdate a i x) i = x := by simp [labelUpdate]

theorem labelCoord_update_ne {d : ℕ} (a : Label d) (i : Fin d) (x : Bits (N i.val))
    (j : Fin d) (h : j ≠ i) : labelCoord (labelUpdate a i x) j = labelCoord a j := by
  simp [labelUpdate, h]

end GeneralizedKServer.TowerLowerBound

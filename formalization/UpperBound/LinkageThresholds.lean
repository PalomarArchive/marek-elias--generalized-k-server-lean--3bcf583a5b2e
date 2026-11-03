module

public import UpperBound.SingleLinkage

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Strict threshold classes and stability above changed edge levels -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.SingleLinkage
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

def threshold (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a) (r : ℝ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ q a b < r
  symm := ⟨by intro a b h; exact ⟨Ne.symm h.1, by simpa only [hq b a] using! h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem height_mapLe (q : V → V → ℝ) {G H : SimpleGraph V} (h : G ≤ H)
    {a b : V} (w : G.Walk a b) : height q (w.mapLe h) = height q w := by
  induction w with
  | nil => rfl
  | cons h w ih => simp [Walk.mapLe, Walk.map_cons, height, ih]

omit [Fintype V] [DecidableEq V] in
theorem reachable_of_height_lt (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a) (r : ℝ)
    {a b : V} (w : (⊤ : SimpleGraph V).Walk a b) (hw : height q w < r) :
    (threshold q hq r).Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih =>
    have ht := max_lt_iff.mp hw
    exact (show (threshold q hq r).Adj _ _ from ⟨by simpa using! h, ht.1⟩).reachable.trans (ih ht.2)

omit [Fintype V] [DecidableEq V] in
theorem height_threshold_lt (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a) (r : ℝ) (hr : 0 < r)
    {a b : V} (w : (threshold q hq r).Walk a b) : height q w < r := by
  induction w with
  | nil => exact hr
  | cons h w ih => exact max_lt h.2 ih

theorem strict_threshold (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a) (r : ℝ) (hr : 0 < r)
    (a b : V) : distance q a b < r ↔ (threshold q hq r).Reachable a b := by
  constructor
  · exact reachable_of_height_lt q hq r (best q a b).val
  · rintro ⟨w⟩
    have h := distance_le_walk q (w.mapLe le_top)
    rw [height_mapLe] at h
    exact h.trans_lt (height_threshold_lt q hq r hr w)

def AgreementAbove (q q' : V → V → ℝ) (R : ℝ) : Prop :=
  ∀ a b, q a b ≠ q' a b → q a b ≤ R ∧ q' a b ≤ R

omit [Fintype V] [DecidableEq V] in
theorem cuts_of_agreement {q q' : V → V → ℝ} {R r : ℝ} (h : AgreementAbove q q' R) (hr : R < r)
    (a b : V) : q a b < r ↔ q' a b < r := by
  by_cases he : q a b = q' a b
  · rw [he]
  · have hh := h a b he
    exact iff_of_true (hh.1.trans_lt hr) (hh.2.trans_lt hr)

omit [Fintype V] [DecidableEq V] in
theorem agreement_of_cuts {q q' : V → V → ℝ} {R : ℝ}
    (h : ∀ r, R < r → ∀ a b, q a b < r ↔ q' a b < r) : AgreementAbove q q' R := by
  intro a b hn
  have hle (u v : ℝ) (huv : u ≠ v) (hc : ∀ r, R < r → (u < r ↔ v < r)) : u ≤ R := by
    by_contra! hu
    rcases lt_or_gt_of_ne huv with huv | hvu
    · have hh := (hc v (hu.trans huv)).mp huv
      exact lt_irrefl _ hh
    · have hh := (hc u hu).mpr hvu
      exact lt_irrefl _ hh
  exact ⟨hle _ _ hn (fun r hr => h r hr a b),
    hle _ _ (Ne.symm hn) (fun r hr => (h r hr a b).symm)⟩

theorem linkage_agreement {q q' : V → V → ℝ} (hq : ∀ a b, q a b = q b a)
    (hq' : ∀ a b, q' a b = q' b a) {R : ℝ} (hR : 0 ≤ R) (h : AgreementAbove q q' R) :
    AgreementAbove (distance q) (distance q') R := by
  apply agreement_of_cuts
  intro r hr a b
  rw [strict_threshold q hq r (hR.trans_lt hr), strict_threshold q' hq' r (hR.trans_lt hr)]
  have he : threshold q hq r = threshold q' hq' r := by
    ext a b
    exact and_congr_right (fun _ => cuts_of_agreement h hr a b)
  rw [he]

end GeneralizedKServer.UpperBound.SingleLinkage

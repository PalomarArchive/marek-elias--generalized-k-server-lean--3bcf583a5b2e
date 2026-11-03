module

public import UpperBound.DistanceQuantizer

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Minimum-bottleneck simple paths on finite named terminals (MT2--MT3) -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.SingleLinkage
open SimpleGraph
variable {V : Type*}

def height (q : V → V → ℝ) {G : SimpleGraph V} : {a b : V} → G.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ w => max (q a b) (height q w)

theorem height_nonneg (q : V → V → ℝ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    0 ≤ height q w := by
  induction w with
  | nil => exact le_rfl
  | cons h w ih => exact ih.trans (le_max_right _ _)

theorem height_le_iff (q : V → V → ℝ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    {r : ℝ} (hr : 0 ≤ r) : height q w ≤ r ↔ ∀ d ∈ w.darts, q d.fst d.snd ≤ r := by
  induction w with
  | nil => simp [height, hr]
  | cons h w ih => simp [height, Walk.darts_cons, ih]

theorem height_toPath_le [DecidableEq V] (q : V → V → ℝ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    height q w.toPath.val ≤ height q w := by
  apply (height_le_iff q _ (height_nonneg q w)).mpr
  intro d hd
  exact (height_le_iff q w (height_nonneg q w)).mp le_rfl d (Walk.darts_toPath_subset w hd)

theorem height_append (q : V → V → ℝ) {G : SimpleGraph V} {a b c : V}
    (w : G.Walk a b) (v : G.Walk b c) : height q (w.append v) = max (height q w) (height q v) := by
  induction w with
  | nil => simp [height, max_eq_right (height_nonneg q v)]
  | cons h w ih => simp [height, ih, max_assoc]

theorem height_reverse (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a)
    {G : SimpleGraph V} {a b : V} (w : G.Walk a b) : height q w.reverse = height q w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [Walk.reverse_cons, height_append, ih, height]
    rw [hq]
    have hn := height_nonneg q w
    rw [max_left_comm, max_eq_left hn]

variable [Fintype V] [DecidableEq V]

def direct (a b : V) : (⊤ : SimpleGraph V).Walk a b :=
  if h : a = b then h ▸ Walk.nil else Walk.cons (by simpa using! h) Walk.nil

def best (q : V → V → ℝ) (a b : V) : (⊤ : SimpleGraph V).Path a b := by
  letI : Nonempty ((⊤ : SimpleGraph V).Path a b) := ⟨(direct a b).toPath⟩
  exact (Finset.univ.exists_min_image (fun p : (⊤ : SimpleGraph V).Path a b => height q p.val) Finset.univ_nonempty).choose

def distance (q : V → V → ℝ) (a b : V) : ℝ := height q (best q a b).val

theorem distance_le_path (q : V → V → ℝ) {a b : V} (p : (⊤ : SimpleGraph V).Path a b) :
    distance q a b ≤ height q p.val := by
  letI : Nonempty ((⊤ : SimpleGraph V).Path a b) := ⟨(direct a b).toPath⟩
  exact (Finset.univ.exists_min_image (fun p : (⊤ : SimpleGraph V).Path a b => height q p.val) Finset.univ_nonempty).choose_spec.2 p (Finset.mem_univ _)

theorem distance_le_walk (q : V → V → ℝ) {a b : V} (w : (⊤ : SimpleGraph V).Walk a b) :
    distance q a b ≤ height q w := (distance_le_path q w.toPath).trans (height_toPath_le q w)

theorem nonneg (q : V → V → ℝ) (a b : V) : 0 ≤ distance q a b := height_nonneg q _

theorem self (q : V → V → ℝ) (a : V) : distance q a a = 0 :=
  le_antisymm (distance_le_walk q Walk.nil) (nonneg q a a)

theorem comm (q : V → V → ℝ) (hq : ∀ a b, q a b = q b a) (a b : V) : distance q a b = distance q b a := by
  apply le_antisymm
  · exact (distance_le_walk q (best q b a).val.reverse).trans_eq (height_reverse q hq _)
  · exact (distance_le_walk q (best q a b).val.reverse).trans_eq (height_reverse q hq _)

theorem triangle_max (q : V → V → ℝ) (a b c : V) :
    distance q a c ≤ max (distance q a b) (distance q b c) := by
  have h := distance_le_walk q ((best q a b).val.append (best q b c).val)
  rwa [height_append] at h

theorem le_entry (q : V → V → ℝ) (hq0 : ∀ a b, 0 ≤ q a b) (a b : V) : distance q a b ≤ q a b := by
  by_cases h : a = b
  · subst b; rw [self]; exact hq0 _ _
  · have hh := distance_le_walk q (Walk.cons (show (⊤ : SimpleGraph V).Adj a b from by simpa using! h) Walk.nil)
    simpa only [height, max_eq_left (hq0 a b)] using! hh

omit [Fintype V] [DecidableEq V] in
theorem height_value (q : V → V → ℝ) {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    height q w = 0 ∨ ∃ a b, height q w = q a b := by
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c h w ih =>
    by_cases hm : q a b ≤ height q w
    · simpa only [height, max_eq_right hm] using! ih
    · exact Or.inr ⟨a, b, max_eq_left (le_of_not_ge hm)⟩

theorem value (q : V → V → ℝ) (a b : V) : distance q a b = 0 ∨ ∃ c d, distance q a b = q c d :=
  height_value q _

omit [Fintype V] [DecidableEq V] in
theorem physical_walk_bound {X : Type*} [PseudoMetricSpace X] (A : V → X) (q : V → V → ℝ)
    (hq : ∀ a b, dist (A a) (A b) ≤ q a b) {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (r : ℝ) (hr : height q w ≤ r) : dist (A a) (A b) ≤ w.length * r := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have hq' := (max_le_iff.mp hr).1
    have ht := ih (max_le_iff.mp hr).2
    have hd := dist_triangle (A a) (A b) (A c)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [hq a b]

theorem physical_bound {P : ℕ} {X : Type*} [PseudoMetricSpace X] (A : Fin P → X)
    (q : Fin P → Fin P → ℝ) (hq : ∀ a b, dist (A a) (A b) ≤ q a b) (a b : Fin P) :
    dist (A a) (A b) ≤ (P - 1 : ℕ) * distance q a b := by
  have h := physical_walk_bound A q hq (best q a b).val (distance q a b) le_rfl
  have hl : (best q a b).val.length < P := by simpa using! (best q a b).property.length_lt
  have hc : ((best q a b).val.length : ℝ) ≤ (P - 1 : ℕ) := by exact_mod_cast (show (best q a b).val.length ≤ P - 1 by omega)
  exact h.trans (mul_le_mul_of_nonneg_right hc (nonneg q a b))

end GeneralizedKServer.UpperBound.SingleLinkage

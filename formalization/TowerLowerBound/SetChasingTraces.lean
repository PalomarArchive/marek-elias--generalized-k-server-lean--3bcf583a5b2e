module

public import TowerLowerBound.OuterGeometry

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Designated serving vertices and movement accounting on the integer line.
Anchors used for shortcutting are never silently inserted as serving vertices. -/

namespace GeneralizedKServer.TowerLowerBound

def lineCost (start : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.dist start x + lineCost x xs

def lineEnd (start : ℕ) : List ℕ → ℕ
  | [] => start
  | x :: xs => lineEnd x xs

theorem lineEnd_mem (Y : Finset ℕ) {start : ℕ} {xs : List ℕ}
    (hstart : start ∈ Y) (hxs : ∀ x ∈ xs, x ∈ Y) : lineEnd start xs ∈ Y := by
  induction xs generalizing start with
  | nil => exact hstart
  | cons x xs ih => exact ih (hxs x (by simp)) (fun y hy => hxs y (by simp [hy]))

theorem lineCost_append (start : ℕ) (xs ys : List ℕ) :
    lineCost start (xs ++ ys) = lineCost start xs + lineCost (lineEnd start xs) ys := by
  induction xs generalizing start with
  | nil => simp [lineCost, lineEnd]
  | cons x xs ih => simp only [List.cons_append, lineCost, lineEnd, ih, Nat.add_assoc]

theorem lineCost_relocate (start anchor : ℕ) (xs : List ℕ) :
    lineCost start xs ≤ Nat.dist start anchor + lineCost anchor xs := by
  cases xs with
  | nil => simp [lineCost]
  | cons x xs =>
    have := Nat.dist.triangle_inequality start anchor x
    simp only [lineCost]
    omega

/-- Serving vertices are `xs ++ ys`. The anchor appears only in the budget.
This remains valid when either piece is empty, and discards a terminal return. -/
theorem serving_splice_through_anchor (start anchor : ℕ) (xs ys : List ℕ) :
    lineCost start (xs ++ ys) ≤
      lineCost start xs + Nat.dist (lineEnd start xs) anchor + lineCost anchor ys := by
  rw [lineCost_append]
  have := lineCost_relocate (lineEnd start xs) anchor ys
  omega

theorem lineCost_shift (a start : ℕ) (xs : List ℕ) :
    lineCost (a + start) (xs.map (a + ·)) = lineCost start xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lineCost, Nat.dist_add_add_left, ih]

theorem lineEnd_shift (a start : ℕ) (xs : List ℕ) :
    lineEnd (a + start) (xs.map (a + ·)) = a + lineEnd start xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem lineCost_replicate (a n : ℕ) : lineCost a (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lineCost, ih]

theorem lineEnd_replicate (a n : ℕ) : lineEnd a (List.replicate n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, lineEnd] using! ih

structure SetTrace (Y : Finset ℕ) (start : ℕ) (requests : List (Finset ℕ)) where
  points : List ℕ
  start_mem : start ∈ Y
  admissible : List.Forall₂ (fun x S => x ∈ S ∧ x ∈ Y) points requests

def SetTrace.cost {Y start requests} (P : SetTrace Y start requests) : ℕ := lineCost start P.points

theorem SetTrace.length {Y start requests} (P : SetTrace Y start requests) :
    P.points.length = requests.length := P.admissible.length_eq

theorem SetTrace.supported {Y start requests} (P : SetTrace Y start requests) :
    ∀ x ∈ P.points, x ∈ Y := by
  have h : List.Forall₂ (fun x S => x ∈ Y ∧ x ∈ S) P.points requests :=
    P.admissible.imp (fun _ _ h => ⟨h.2, h.1⟩)
  exact ((List.forall₂_and_left P.points requests).mp h).1

def SetTrace.rebase {Y a Q} (P : SetTrace Y a Q) (b : ℕ) (hb : b ∈ Y) : SetTrace Y b Q where
  points := P.points
  start_mem := hb
  admissible := P.admissible

theorem SetTrace.rebase_cost {Y a Q} (P : SetTrace Y a Q) (b : ℕ) (hb : b ∈ Y) :
    (P.rebase b hb).cost ≤ Nat.dist b a + P.cost := lineCost_relocate _ _ _

def SetTrace.snoc {Y a Q} (P : SetTrace Y a Q) (S : Finset ℕ) (q : ℕ)
    (hq : q ∈ S) (hy : q ∈ Y) : SetTrace Y a (Q ++ [S]) where
  points := P.points ++ [q]
  start_mem := P.start_mem
  admissible := List.rel_append P.admissible (List.Forall₂.cons ⟨hq, hy⟩ List.Forall₂.nil)

theorem SetTrace.snoc_cost {Y a Q S q hq hy} (P : SetTrace Y a Q) :
    (P.snoc S q hq hy).cost = P.cost + Nat.dist (lineEnd a P.points) q := by
  simp [SetTrace.cost, SetTrace.snoc, lineCost_append, lineCost]

theorem lineEnd_append (a : ℕ) (xs ys : List ℕ) :
    lineEnd a (xs ++ ys) = lineEnd (lineEnd a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

@[simp] theorem SetTrace.snoc_end {Y a Q S q hq hy} (P : SetTrace Y a Q) :
    lineEnd a (P.snoc S q hq hy).points = q := by
  simp [SetTrace.snoc, lineEnd_append, lineEnd]

def SetTrace.append {Y a b Q R} (P : SetTrace Y a Q) (T : SetTrace Y b R) : SetTrace Y a (Q ++ R) where
  points := P.points ++ T.points
  start_mem := P.start_mem
  admissible := List.rel_append P.admissible T.admissible

theorem SetTrace.splice_cost {Y a b Q R} (P : SetTrace Y a Q) (T : SetTrace Y b R) :
    (P.append T).cost ≤ P.cost + Nat.dist (lineEnd a P.points) b + T.cost :=
  serving_splice_through_anchor a b P.points T.points

def SetTrace.stationary {Y : Finset ℕ} (a : ℕ) (Q : List (Finset ℕ))
    (ha : a ∈ Y) (hQ : ∀ S ∈ Q, a ∈ S) : SetTrace Y a Q where
  points := List.replicate Q.length a
  start_mem := ha
  admissible := by
    induction Q with
    | nil => exact List.Forall₂.nil
    | cons S Q ih =>
      simp only [List.length_cons, List.replicate_succ]
      exact List.Forall₂.cons ⟨hQ S (by simp), ha⟩ (ih (fun T hT => hQ T (by simp [hT])))

@[simp] theorem SetTrace.stationary_cost {Y a Q ha hQ} :
    (SetTrace.stationary (Y := Y) a Q ha hQ).cost = 0 := lineCost_replicate _ _

@[simp] theorem SetTrace.stationary_end {Y a Q ha hQ} :
    lineEnd a (SetTrace.stationary (Y := Y) a Q ha hQ).points = a := lineEnd_replicate _ _

end GeneralizedKServer.TowerLowerBound

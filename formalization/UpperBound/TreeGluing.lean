module

public import UpperBound.Gluing
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Gluing finite rooted trees and time paths

A rooted tree is represented in a topological ordering: start with its root,
then attach each new vertex to an existing one. No bounded depth or branching
assumption is used. The resulting law preserves every prescribed edge coupling.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

universe u
variable {α : Type u} [Fintype α]

inductive OrderedTree : ℕ → Type
  | root : OrderedTree 0
  | attach {n : ℕ} (tree : OrderedTree n) (parent : Fin (n + 1)) : OrderedTree (n + 1)

namespace OrderedTree

def parent : {n : ℕ} → OrderedTree n → Fin n → Fin (n + 1)
  | _, .root => Fin.elim0
  | _, .attach T p => Fin.lastCases p.castSucc (fun i => (T.parent i).castSucc)

@[simp] theorem parent_attach_old {n : ℕ} (T : OrderedTree n) (p : Fin (n+1)) (i : Fin n) :
    (T.attach p).parent i.castSucc = (T.parent i).castSucc := by simp [parent]

@[simp] theorem parent_attach_last {n : ℕ} (T : OrderedTree n) (p : Fin (n+1)) :
    (T.attach p).parent (Fin.last n) = p.castSucc := by simp [parent]

theorem parent_lt_child {n : ℕ} (T : OrderedTree n) (i : Fin n) :
    (T.parent i).val < i.succ.val := by
  induction T with
  | root => exact Fin.elim0 i
  | @attach n T p ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp; omega
    · rw [parent_attach_old]
      exact ih j

private theorem snoc_extension {n : ℕ} (π : FiniteLaw (Fin n → α)) (a : Fin n)
    (q : FiniteLaw α) (G : Coupling (π.map (fun x => x a)) q) :
    ∃ ρ : FiniteLaw (Fin (n+1) → α),
      ρ.map Fin.init = π ∧ ρ.map (fun x => (x a.castSucc, x (Fin.last n))) = G.joint := by
  let E := Coupling.extend π (fun x => x a) G
  let ρ : FiniteLaw (Fin (n+1) → α) := E.map (fun xa => Fin.snoc xa.1 xa.2)
  refine ⟨ρ, ?_, ?_⟩
  · change (E.map _).map _ = _
    rw [FiniteLaw.map_map]
    simpa only [Function.comp_def, Fin.init_snoc] using! Coupling.extend_fst π (fun x => x a) G
  · change (E.map _).map _ = _
    rw [FiniteLaw.map_map]
    simpa only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using!
      Coupling.extend_pair π (fun x => x a) G

/-- One joint law simultaneously realizes all vertex laws and all edge couplings. -/
theorem exists_joint {n : ℕ} (T : OrderedTree n) (μ : Fin (n+1) → FiniteLaw α)
    (G : ∀ i : Fin n, Coupling (μ (T.parent i)) (μ i.succ)) :
    ∃ π : FiniteLaw (Fin (n+1) → α),
      (∀ i, π.map (fun x => x i) = μ i) ∧
      (∀ i : Fin n, π.map (fun x => (x (T.parent i), x i.succ)) = (G i).joint) := by
  induction T with
  | root =>
    refine ⟨(μ 0).map (fun a _ => a), ?_, fun i => Fin.elim0 i⟩
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rw [FiniteLaw.map_map]
    exact (μ 0).map_id
  | @attach n T p ih =>
    let μ' : Fin (n+1) → FiniteLaw α := fun i => μ i.castSucc
    let G' : ∀ i : Fin n, Coupling (μ' (T.parent i)) (μ' i.succ) := fun i =>
      { joint := (G i.castSucc).joint
        fst := by simpa only [parent_attach_old] using! (G i.castSucc).fst
        snd := (G i.castSucc).snd }
    obtain ⟨π, hm, he⟩ := ih μ' G'
    let J : Coupling (π.map (fun x => x p)) (μ (Fin.last (n+1))) :=
      { joint := (G (Fin.last n)).joint
        fst := by
          rw [(G (Fin.last n)).fst, parent_attach_last]
          exact (hm p).symm
        snd := (G (Fin.last n)).snd }
    obtain ⟨ρ, hinit, hnew⟩ := snoc_extension π p (μ (Fin.last (n+1))) J
    refine ⟨ρ, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h := congrArg (fun law : FiniteLaw (α × α) => law.map Prod.snd) hnew
        simpa only [FiniteLaw.map_map, J.snd] using! h
      · have h := congrArg (fun law : FiniteLaw (Fin (n+1) → α) => law.map (fun x => x j)) hinit
        simpa only [FiniteLaw.map_map, hm j] using! h
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [parent_attach_last] using! hnew
      · have h := congrArg (fun law : FiniteLaw (Fin (n+1) → α) =>
          law.map (fun x => (x (T.parent j), x j.succ))) hinit
        try dsimp only at h
        rw [he j] at h
        simpa only [FiniteLaw.map_map, parent_attach_old] using! h

def path : (n : ℕ) → OrderedTree n
  | 0 => .root
  | n+1 => (path n).attach (Fin.last n)

@[simp] theorem path_parent (n : ℕ) (i : Fin n) : (path n).parent i = i.castSucc := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [path]
    · simp [path, ih]

end OrderedTree

theorem exists_path_law (n : ℕ) (μ : Fin (n+1) → FiniteLaw α)
    (G : ∀ t : Fin n, Coupling (μ t.castSucc) (μ t.succ)) :
    ∃ π : FiniteLaw (Fin (n+1) → α),
      (∀ t, π.map (fun x => x t) = μ t) ∧
      (∀ t : Fin n, π.map (fun x => (x t.castSucc, x t.succ)) = (G t).joint) := by
  let G' : ∀ t : Fin n, Coupling (μ ((OrderedTree.path n).parent t)) (μ t.succ) := fun t =>
    { joint := (G t).joint
      fst := by simpa only [OrderedTree.path_parent] using! (G t).fst
      snd := (G t).snd }
  obtain ⟨π, hm, he⟩ := (OrderedTree.path n).exists_joint μ G'
  exact ⟨π, hm, fun t => by simpa only [OrderedTree.path_parent] using! he t⟩

/-- The glued path pays exactly the sum of the prescribed edge transport costs. -/
theorem path_expected_cost {n : ℕ} (μ : Fin (n+1) → FiniteLaw α)
    (G : ∀ t : Fin n, Coupling (μ t.castSucc) (μ t.succ))
    (π : FiniteLaw (Fin (n+1) → α))
    (hedge : ∀ t : Fin n, π.map (fun x => (x t.castSucc, x t.succ)) = (G t).joint)
    (d : α → α → ℝ) :
    π.expect (fun x => ∑ t : Fin n, d (x t.castSucc) (x t.succ)) = ∑ t, (G t).cost d := by
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h := congrArg (fun law : FiniteLaw (α × α) => law.expect (fun ab => d ab.1 ab.2)) (hedge t)
  simpa only [FiniteLaw.expect_map] using! h

/-- Optimal consecutive couplings are realized on one finite probability space. -/
theorem exists_optimal_path_law (n : ℕ) (μ : Fin (n+1) → FiniteLaw α) (d : α → α → ℝ) :
    ∃ π : FiniteLaw (Fin (n+1) → α),
      (∀ t, π.map (fun x => x t) = μ t) ∧
      π.expect (fun x => ∑ t : Fin n, d (x t.castSucc) (x t.succ)) =
        ∑ t : Fin n, W1 d (μ t.castSucc) (μ t.succ) := by
  let G : ∀ t : Fin n, Coupling (μ t.castSucc) (μ t.succ) :=
    fun t => Coupling.optimal (μ t.castSucc) (μ t.succ) d
  obtain ⟨π, hm, he⟩ := exists_path_law n μ G
  exact ⟨π, hm, path_expected_cost μ G π he d⟩

end GeneralizedKServer.UpperBound

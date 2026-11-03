module

public import UpperBound.FiniteLaw

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Finite couplings and optimal transport

A coupling is a joint law with the specified marginals, equivalently a
nonnegative matrix with prescribed row and column sums. Costs are explicit
functions, so configuration transport can use the sum metric from `Model`.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace GeneralizedKServer.UpperBound
universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

structure Coupling (p : FiniteLaw α) (q : FiniteLaw β) where
  joint : FiniteLaw (α × β)
  fst : joint.map Prod.fst = p
  snd : joint.map Prod.snd = q

namespace Coupling
variable {p : FiniteLaw α} {q : FiniteLaw β}

instance : CoeFun (Coupling p q) (fun _ => α → β → ℝ) := ⟨fun G a b => G.joint (a,b)⟩

theorem nonneg (G : Coupling p q) (a : α) (b : β) : 0 ≤ G a b := G.joint.nonneg _

theorem row_sum (G : Coupling p q) (a : α) : ∑ b, G a b = p a := by
  simpa only [FiniteLaw.map_fst_apply] using! congrArg (fun r : FiniteLaw α => r a) G.fst

theorem col_sum (G : Coupling p q) (b : β) : ∑ a, G a b = q b := by
  simpa only [FiniteLaw.map_snd_apply] using! congrArg (fun r : FiniteLaw β => r b) G.snd

theorem le_left (G : Coupling p q) (a : α) (b : β) : G a b ≤ p a := by
  rw [← G.row_sum a]
  exact Finset.single_le_sum (fun b _ => G.nonneg a b) (Finset.mem_univ b)

theorem le_right (G : Coupling p q) (a : α) (b : β) : G a b ≤ q b := by
  rw [← G.col_sum b]
  exact Finset.single_le_sum (fun a _ => G.nonneg a b) (Finset.mem_univ a)

def ofMatrix (g : α → β → ℝ) (hn : ∀ a b, 0 ≤ g a b)
    (hr : ∀ a, ∑ b, g a b = p a) (hc : ∀ b, ∑ a, g a b = q b) : Coupling p q where
  joint :=
    { prob := fun ab => g ab.1 ab.2
      nonneg := fun ab => hn _ _
      total := by simp [Fintype.sum_prod_type, hr, p.total] }
  fst := by ext a; rw [FiniteLaw.map_fst_apply]; exact hr a
  snd := by ext b; rw [FiniteLaw.map_snd_apply]; exact hc b

@[simp] theorem ofMatrix_apply (g : α → β → ℝ) (hn hr hc) (a : α) (b : β) :
    (ofMatrix (p := p) (q := q) g hn hr hc) a b = g a b := rfl

def ofJoint (π : FiniteLaw (α × β)) : Coupling (π.map Prod.fst) (π.map Prod.snd) := ⟨π, rfl, rfl⟩

def prod (p : FiniteLaw α) (q : FiniteLaw β) : Coupling p q :=
  ⟨p.prod q, p.prod_fst q, p.prod_snd q⟩

def diagonal (p : FiniteLaw α) : Coupling p p where
  joint := p.map (fun a => (a,a))
  fst := by rw [FiniteLaw.map_map]; exact p.map_id
  snd := by rw [FiniteLaw.map_map]; exact p.map_id

def swap (G : Coupling p q) : Coupling q p where
  joint := G.joint.map Prod.swap
  fst := by rw [FiniteLaw.map_map]; exact G.snd
  snd := by rw [FiniteLaw.map_map]; exact G.fst

def map (G : Coupling p q) (f : α → γ) (g : β → δ) : Coupling (p.map f) (q.map g) where
  joint := G.joint.map (Prod.map f g)
  fst := by
    have heq : (G.joint.map (Prod.map f g)).map Prod.fst = (G.joint.map Prod.fst).map f := by
      simp only [FiniteLaw.map_map]; rfl
    rw [heq, G.fst]
  snd := by
    have heq : (G.joint.map (Prod.map f g)).map Prod.snd = (G.joint.map Prod.snd).map g := by
      simp only [FiniteLaw.map_map]; rfl
    rw [heq, G.snd]

theorem expect_fst (G : Coupling p q) (f : α → ℝ) :
    G.joint.expect (fun ab => f ab.1) = p.expect f := by
  rw [← FiniteLaw.expect_map, G.fst]

theorem expect_snd (G : Coupling p q) (f : β → ℝ) :
    G.joint.expect (fun ab => f ab.2) = q.expect f := by
  rw [← FiniteLaw.expect_map, G.snd]

def cost (G : Coupling p q) (c : α → β → ℝ) : ℝ := G.joint.expect (fun ab => c ab.1 ab.2)

theorem cost_eq_sum (G : Coupling p q) (c : α → β → ℝ) :
    G.cost c = ∑ a, ∑ b, G a b * c a b := by
  simp only [cost, FiniteLaw.expect, Fintype.sum_prod_type]

theorem cost_nonneg (G : Coupling p q) {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) :
    0 ≤ G.cost c := G.joint.expect_nonneg fun ab => hc ab.1 ab.2

theorem cost_mono (G : Coupling p q) {c d : α → β → ℝ} (h : ∀ a b, c a b ≤ d a b) :
    G.cost c ≤ G.cost d := G.joint.expect_mono fun ab => h ab.1 ab.2

theorem cost_swap (G : Coupling p q) (c : β → α → ℝ) :
    G.swap.cost c = G.cost (fun a b => c b a) := by
  exact G.joint.expect_map Prod.swap _

theorem cost_map (G : Coupling p q) (f : α → γ) (g : β → δ) (c : γ → δ → ℝ) :
    (G.map f g).cost c = G.cost (fun a b => c (f a) (g b)) :=
  G.joint.expect_map (Prod.map f g) _

theorem cost_diagonal (p : FiniteLaw α) (c : α → α → ℝ) (hc : ∀ a, c a a = 0) :
    (diagonal p).cost c = 0 := by
  change (p.map (fun a => (a,a))).expect _ = 0
  rw [FiniteLaw.expect_map]
  simp [hc]

/-- Compactness is proved for the actual marginal-constrained matrix polytope. -/
theorem exists_min_cost (p : FiniteLaw α) (q : FiniteLaw β) (c : α → β → ℝ) :
    ∃ G : Coupling p q, ∀ J : Coupling p q, G.cost c ≤ J.cost c := by
  let S : Set (α → β → ℝ) := {g | (∀ a b, 0 ≤ g a b) ∧
    (∀ a, ∑ b, g a b = p a) ∧ (∀ b, ∑ a, g a b = q b)}
  have closed : IsClosed S := by
    dsimp [S]
    simp only [Set.setOf_and, Set.setOf_forall]
    refine (isClosed_iInter fun a => isClosed_iInter fun b => ?_).inter
      ((isClosed_iInter fun a => ?_).inter (isClosed_iInter fun b => ?_))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have bounded : S ⊆ Set.Icc (0 : α → β → ℝ) 1 := by
    intro g hg
    refine ⟨hg.1, fun a b => ?_⟩
    have h : g a b ≤ p a := by
      rw [← hg.2.1 a]
      exact Finset.single_le_sum (fun b _ => hg.1 a b) (Finset.mem_univ b)
    exact h.trans (p.prob_le_one a)
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed bounded
  have ne : S.Nonempty := ⟨fun a b => (prod p q) a b,
    (prod p q).nonneg, (prod p q).row_sum, (prod p q).col_sum⟩
  have cont : Continuous (fun g : α → β → ℝ => ∑ a, ∑ b, g a b * c a b) := by fun_prop
  obtain ⟨g, hg, hmin⟩ := compact.exists_isMinOn ne cont.continuousOn
  refine ⟨ofMatrix g hg.1 hg.2.1 hg.2.2, fun J => ?_⟩
  rw [cost_eq_sum, J.cost_eq_sum]
  exact hmin ⟨J.nonneg, J.row_sum, J.col_sum⟩

def optimal (p : FiniteLaw α) (q : FiniteLaw β) (c : α → β → ℝ) : Coupling p q :=
  (exists_min_cost p q c).choose

theorem optimal_le (p : FiniteLaw α) (q : FiniteLaw β) (c : α → β → ℝ) (G : Coupling p q) :
    (optimal p q c).cost c ≤ G.cost c := (exists_min_cost p q c).choose_spec G

end Coupling

/-- Optimal transport with an explicit cost; no ambient Pi metric is substituted. -/
def transportCost (c : α → β → ℝ) (p : FiniteLaw α) (q : FiniteLaw β) : ℝ :=
  (Coupling.optimal p q c).cost c

theorem transportCost_le (c : α → β → ℝ) {p : FiniteLaw α} {q : FiniteLaw β} (G : Coupling p q) :
    transportCost c p q ≤ G.cost c := Coupling.optimal_le p q c G

theorem transportCost_attained (c : α → β → ℝ) (p : FiniteLaw α) (q : FiniteLaw β) :
    ∃ G : Coupling p q, G.cost c = transportCost c p q := ⟨Coupling.optimal p q c, rfl⟩

theorem transportCost_nonneg {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    (p : FiniteLaw α) (q : FiniteLaw β) : 0 ≤ transportCost c p q :=
  (Coupling.optimal p q c).cost_nonneg hc

theorem transportCost_swap (c : α → β → ℝ) (p : FiniteLaw α) (q : FiniteLaw β) :
    transportCost c p q = transportCost (fun b a => c a b) q p := by
  apply le_antisymm
  · exact (transportCost_le c (Coupling.optimal q p (fun b a => c a b)).swap).trans_eq
      ((Coupling.optimal q p (fun b a => c a b)).cost_swap c)
  · exact (transportCost_le _ (Coupling.optimal p q c).swap).trans_eq
      ((Coupling.optimal p q c).cost_swap _)

theorem transportCost_map_le {p : FiniteLaw α} {q : FiniteLaw β} (f : α → γ) (g : β → δ)
    (c : α → β → ℝ) (d : γ → δ → ℝ) (h : ∀ a b, d (f a) (g b) ≤ c a b) :
    transportCost d (p.map f) (q.map g) ≤ transportCost c p q := by
  let G := Coupling.optimal p q c
  exact (transportCost_le d (G.map f g)).trans ((G.cost_map f g d).le.trans (G.cost_mono h))

abbrev W1 (d : α → α → ℝ) (p q : FiniteLaw α) : ℝ := transportCost d p q

theorem W1_self (d : α → α → ℝ) (hd : ∀ a b, 0 ≤ d a b) (h₀ : ∀ a, d a a = 0)
    (p : FiniteLaw α) : W1 d p p = 0 := by
  exact le_antisymm ((transportCost_le d (Coupling.diagonal p)).trans_eq
    (Coupling.cost_diagonal p d h₀)) (transportCost_nonneg hd p p)

theorem W1_symm (d : α → α → ℝ) (hd : ∀ a b, d a b = d b a) (p q : FiniteLaw α) :
    W1 d p q = W1 d q p := by
  change transportCost d p q = transportCost d q p
  calc
    transportCost d p q = transportCost (fun b a => d a b) q p := transportCost_swap d p q
    _ = transportCost d q p := by
      congr 1
      funext a b
      exact hd _ _

end GeneralizedKServer.UpperBound

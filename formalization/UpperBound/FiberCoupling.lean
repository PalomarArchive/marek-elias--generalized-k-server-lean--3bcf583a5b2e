module

public import UpperBound.Gluing

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Lifting a category coupling through conditional fibers -/

noncomputable section
namespace GeneralizedKServer.UpperBound.Coupling

universe u v w z
variable {α : Type u} {β : Type v} {C : Type w} {D : Type z}
variable [Fintype α] [Fintype β] [Fintype C] [Fintype D]

/-- The lifted coupling has the original marginals and exactly the prescribed
joint category law. No surjectivity or positive mass for every category is needed. -/
theorem exists_category_lift (p : FiniteLaw α) (q : FiniteLaw β) (f : α → C) (g : β → D)
    (G : Coupling (p.map f) (q.map g)) :
    ∃ J : Coupling p q, J.joint.map (Prod.map f g) = G.joint := by
  let L : Coupling p (q.map g) := liftLeft p f G
  let R : Coupling q p := liftLeft q g L.swap
  refine ⟨R.swap, ?_⟩
  have hR := liftLeft_pair q g L.swap
  have h := congrArg (fun law : FiniteLaw (D × α) => law.map (fun da => (f da.2, da.1))) hR
  simp only [FiniteLaw.map_map] at h
  calc
    R.swap.joint.map (Prod.map f g) = R.joint.map (fun ba => (f ba.2,g ba.1)) := by
      change (R.joint.map Prod.swap).map _ = _
      rw [FiniteLaw.map_map]
      rfl
    _ = L.joint.map (Prod.map f id) := by
      change ((liftLeft q g L.swap).joint.map (fun ba => (f ba.2,g ba.1))) = _
      simpa only [swap, FiniteLaw.map_map, Function.comp_def, Prod.map_apply] using! h
    _ = G.joint := liftLeft_pair p f G

def liftCategories (p : FiniteLaw α) (q : FiniteLaw β) (f : α → C) (g : β → D)
    (G : Coupling (p.map f) (q.map g)) : Coupling p q :=
  (exists_category_lift p q f g G).choose

theorem liftCategories_projects (p : FiniteLaw α) (q : FiniteLaw β) (f : α → C) (g : β → D)
    (G : Coupling (p.map f) (q.map g)) :
    (liftCategories p q f g G).joint.map (Prod.map f g) = G.joint :=
  (exists_category_lift p q f g G).choose_spec

theorem liftCategories_expect (p : FiniteLaw α) (q : FiniteLaw β) (f : α → C) (g : β → D)
    (G : Coupling (p.map f) (q.map g)) (h : C × D → ℝ) :
    (liftCategories p q f g G).joint.expect (fun ab => h (f ab.1,g ab.2)) = G.joint.expect h := by
  have heq := congrArg (fun law : FiniteLaw (C × D) => law.expect h)
    (liftCategories_projects p q f g G)
  simpa only [FiniteLaw.expect_map, Prod.map_apply] using! heq

end GeneralizedKServer.UpperBound.Coupling

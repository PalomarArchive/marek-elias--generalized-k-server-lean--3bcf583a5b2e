module

public import UpperBound.Coupling

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Conditional kernels, joint extensions, and coupling gluing -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound

universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {Ω : Type z}
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype Ω]

namespace Coupling
variable {p : FiniteLaw α} {q : FiniteLaw β} {r : FiniteLaw γ}

/-- The conditional second coordinate, with a normalized fallback on zero rows. -/
def kernel (G : Coupling p q) (a : α) : FiniteLaw β :=
  (G.joint.fiber Prod.fst a).map Prod.snd

theorem kernel_mass (G : Coupling p q) (a : α) (b : β) : p a * G.kernel a b = G a b := by
  change p a * (G.joint.fiber Prod.fst a).map Prod.snd b = _
  rw [FiniteLaw.map_snd_apply, Finset.mul_sum]
  calc
    (∑ x, p a * G.joint.fiber Prod.fst a (x,b)) = ∑ x, if x = a then G.joint (x,b) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [G.fst] using! G.joint.map_mul_fiber Prod.fst a (x,b)
    _ = G a b := by simp

theorem bind_kernel (G : Coupling p q) : p.bind G.kernel = q := by
  ext b
  simp only [FiniteLaw.bind_apply, G.kernel_mass]
  exact G.col_sum b

theorem bind_kernel_joint (G : Coupling p q) :
    p.bind (fun a => (G.kernel a).map (fun b => (a,b))) = G.joint := by
  apply FiniteLaw.ext_expect
  intro f
  rw [FiniteLaw.expect_bind]
  simp_rw [FiniteLaw.expect_map]
  simp only [FiniteLaw.expect,
    Finset.mul_sum, ← mul_assoc, G.kernel_mass, Fintype.sum_prod_type]

/-- Extend an existing joint law, retaining all its correlations. The new variable
is sampled conditionally on the indicated existing observable. -/
def extend (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) : FiniteLaw (Ω × β) :=
  π.bind (fun ω => (G.kernel (X ω)).map (fun b => (ω,b)))

theorem extend_fst (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) :
    (extend π X G).map Prod.fst = π := by
  apply FiniteLaw.ext_expect
  intro f
  simp [extend, FiniteLaw.expect_map, FiniteLaw.expect_bind]

theorem extend_pair (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) :
    (extend π X G).map (fun ab => (X ab.1, ab.2)) = G.joint := by
  apply FiniteLaw.ext_expect
  intro f
  calc
    ((extend π X G).map (fun ab => (X ab.1, ab.2))).expect f =
        π.expect (fun ω => (G.kernel (X ω)).expect (fun b => f (X ω,b))) := by
      simp [extend, FiniteLaw.expect_map, FiniteLaw.expect_bind]
    _ = (π.map X).expect (fun a => (G.kernel a).expect (fun b => f (a,b))) :=
      (π.expect_map X (fun a => (G.kernel a).expect (fun b => f (a,b)))).symm
    _ = G.joint.expect f := by
      have h := congrArg (fun m : FiniteLaw (α × β) => m.expect f) G.bind_kernel_joint
      simpa only [FiniteLaw.expect_bind, FiniteLaw.expect_map] using! h

theorem extend_snd (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) :
    (extend π X G).map Prod.snd = q := by
  have h := congrArg (fun m : FiniteLaw (α × β) => m.map Prod.snd) (extend_pair π X G)
  simpa only [Function.comp_def, FiniteLaw.map_map, G.snd] using! h

def liftLeft (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) : Coupling π q :=
  ⟨extend π X G, extend_fst π X G, extend_snd π X G⟩

theorem liftLeft_pair (π : FiniteLaw Ω) (X : Ω → α) (G : Coupling (π.map X) q) :
    (liftLeft π X G).joint.map (Prod.map X id) = G.joint := extend_pair π X G

/-- Gluing preserves each prescribed edge joint law, not just the vertex marginals. -/
theorem exists_gluing (G : Coupling p q) (J : Coupling q r) :
    ∃ π : FiniteLaw ((α × β) × γ),
      π.map Prod.fst = G.joint ∧ π.map (fun x => (x.1.2,x.2)) = J.joint := by
  let J' : Coupling (G.joint.map Prod.snd) r := ⟨J.joint, J.fst.trans G.snd.symm, J.snd⟩
  exact ⟨extend G.joint Prod.snd J', extend_fst _ _ _, extend_pair _ _ _⟩

theorem exists_composition (G : Coupling p q) (J : Coupling q r)
    (d : α → β → ℝ) (e : β → γ → ℝ) (c : α → γ → ℝ)
    (hc : ∀ a b z, c a z ≤ d a b + e b z) :
    ∃ K : Coupling p r, K.cost c ≤ G.cost d + J.cost e := by
  obtain ⟨π, hfst, hpair⟩ := exists_gluing G J
  let K : Coupling p r :=
    { joint := π.map (fun x => (x.1.1,x.2))
      fst := by
        have h := congrArg (fun μ : FiniteLaw (α × β) => μ.map Prod.fst) hfst
        simpa only [Function.comp_def, FiniteLaw.map_map, G.fst] using! h
      snd := by
        have h := congrArg (fun μ : FiniteLaw (β × γ) => μ.map Prod.snd) hpair
        simpa only [Function.comp_def, FiniteLaw.map_map, J.snd] using! h }
  refine ⟨K, ?_⟩
  change (π.map (fun x => (x.1.1,x.2))).expect _ ≤ _
  rw [FiniteLaw.expect_map]
  calc
    π.expect (fun x => c x.1.1 x.2) ≤ π.expect (fun x => d x.1.1 x.1.2 + e x.1.2 x.2) :=
      π.expect_mono fun x => hc x.1.1 x.1.2 x.2
    _ = G.cost d + J.cost e := by
      rw [FiniteLaw.expect_add]
      have hd := congrArg (fun μ : FiniteLaw (α × β) => μ.expect (fun ab => d ab.1 ab.2)) hfst
      have he := congrArg (fun μ : FiniteLaw (β × γ) => μ.expect (fun ab => e ab.1 ab.2)) hpair
      simp only [FiniteLaw.expect_map] at hd he
      exact congrArg₂ (· + ·) hd he

end Coupling

theorem W1_triangle (d : α → α → ℝ) (hd : ∀ a b c, d a c ≤ d a b + d b c)
    (p q r : FiniteLaw α) : W1 d p r ≤ W1 d p q + W1 d q r := by
  obtain ⟨K, hK⟩ := Coupling.exists_composition (Coupling.optimal p q d)
    (Coupling.optimal q r d) d d d hd
  exact (transportCost_le d K).trans hK

end GeneralizedKServer.UpperBound

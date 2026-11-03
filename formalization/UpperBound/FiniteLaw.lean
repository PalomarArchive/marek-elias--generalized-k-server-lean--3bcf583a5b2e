module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Real-valued laws on finite sets

All operations use finite sums. Laws may have arbitrary real probabilities;
this is a mathematical probability API, not rational executable extraction.
Pushforward preserves distinct source names until their masses are summed.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace GeneralizedKServer.UpperBound

universe u v w

structure FiniteLaw (α : Type u) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : ∑ a, prob a = 1

namespace FiniteLaw

variable {α : Type u} {β : Type v} {γ : Type w}
variable [Fintype α] [Fintype β] [Fintype γ]

instance : CoeFun (FiniteLaw α) (fun _ => α → ℝ) := ⟨FiniteLaw.prob⟩

@[ext] theorem ext {p q : FiniteLaw α} (h : ∀ a, p a = q a) : p = q := by
  cases p; cases q
  congr
  exact funext h

theorem prob_le_one (p : FiniteLaw α) (a : α) : p a ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)

theorem nonempty (p : FiniteLaw α) : Nonempty α := by
  by_contra h
  haveI : IsEmpty α := not_nonempty_iff.mp h
  have := p.total
  simp at this

def expect (p : FiniteLaw α) (f : α → ℝ) : ℝ := ∑ a, p a * f a

@[simp] theorem expect_const (p : FiniteLaw α) (c : ℝ) : p.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, p.total]

theorem expect_nonneg (p : FiniteLaw α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ p.expect f := Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (hf a)

theorem expect_mono (p : FiniteLaw α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

theorem expect_add (p : FiniteLaw α) (f g : α → ℝ) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : FiniteLaw α) (f g : α → ℝ) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (p : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simp [expect, Finset.mul_sum, mul_left_comm]

def mass (p : FiniteLaw α) (E : α → Prop) : ℝ := ∑ a, if E a then p a else 0

theorem mass_eq_expect (p : FiniteLaw α) (E : α → Prop) :
    p.mass E = p.expect (fun a => if E a then 1 else 0) := by
  simp [mass, expect, mul_ite]

theorem mass_nonneg (p : FiniteLaw α) (E : α → Prop) : 0 ≤ p.mass E := by
  apply Finset.sum_nonneg
  intro a _
  split <;> simp_all [p.nonneg]

theorem prob_le_mass (p : FiniteLaw α) {E : α → Prop} {a : α} (ha : E a) :
    p a ≤ p.mass E := by
  calc
    p a = if E a then p a else 0 := by simp [ha]
    _ ≤ p.mass E := by
      unfold mass
      exact Finset.single_le_sum (f := fun b => if E b then p b else 0)
        (fun b _ => by by_cases hb : E b <;> simp [hb, p.nonneg]) (Finset.mem_univ a)

theorem prob_zero_of_mass_zero (p : FiniteLaw α) {E : α → Prop} (h : p.mass E = 0)
    {a : α} (ha : E a) : p a = 0 := le_antisymm (h ▸ p.prob_le_mass ha) (p.nonneg a)

theorem mass_le_one (p : FiniteLaw α) (E : α → Prop) : p.mass E ≤ 1 := by
  rw [mass_eq_expect, ← p.expect_const 1]
  exact p.expect_mono fun a => by split <;> norm_num

@[simp] theorem mass_true (p : FiniteLaw α) : p.mass (fun _ => True) = 1 := by
  simp [mass, p.total]

@[simp] theorem mass_false (p : FiniteLaw α) : p.mass (fun _ => False) = 0 := by simp [mass]

theorem mass_compl (p : FiniteLaw α) (E : α → Prop) :
    p.mass (fun a => ¬ E a) = 1 - p.mass E := by
  have h : p.mass E + p.mass (fun a => ¬ E a) = 1 := by
    rw [mass, mass, ← Finset.sum_add_distrib, ← p.total]
    apply Finset.sum_congr rfl
    intro a _; by_cases h : E a <;> simp [h]
  linarith

def pure (a : α) : FiniteLaw α where
  prob b := if b = a then 1 else 0
  nonneg b := by split <;> norm_num
  total := by simp

@[simp] theorem pure_apply (a b : α) : pure a b = if b = a then 1 else 0 := rfl

@[simp] theorem expect_pure (a : α) (f : α → ℝ) : (pure a).expect f = f a := by
  simp [expect, ite_mul]

def bind (p : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw β where
  prob b := ∑ a, p a * K a b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) ((K a).nonneg b)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FiniteLaw.total, mul_one]
    exact p.total

@[simp] theorem bind_apply (p : FiniteLaw α) (K : α → FiniteLaw β) (b : β) :
    p.bind K b = ∑ a, p a * K a b := rfl

theorem expect_bind (p : FiniteLaw α) (K : α → FiniteLaw β) (f : β → ℝ) :
    (p.bind K).expect f = p.expect (fun a => (K a).expect f) := by
  simp only [expect, bind_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def map (p : FiniteLaw α) (f : α → β) : FiniteLaw β where
  prob b := ∑ a, if f a = b then p a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by split <;> simp_all [p.nonneg]
  total := by rw [Finset.sum_comm]; simpa using! p.total

@[simp] theorem map_apply (p : FiniteLaw α) (f : α → β) (b : β) :
    p.map f b = ∑ a, if f a = b then p a else 0 := rfl

theorem expect_map (p : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (p.map f).expect g = p.expect (fun a => g (f a)) := by
  simp only [expect, map_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem map_eq_bind (p : FiniteLaw α) (f : α → β) : p.map f = p.bind (fun a => pure (f a)) := by
  ext b
  simp [map_apply, mul_ite, eq_comm]

@[simp] theorem map_pure (a : α) (f : α → β) : (pure a).map f = pure (f a) := by
  ext b
  simp only [map_apply, pure_apply]
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro x _ hx; simp [hx]
  · simp

theorem ext_expect {p q : FiniteLaw α} (h : ∀ f : α → ℝ, p.expect f = q.expect f) : p = q := by
  ext a
  simpa [expect, mul_ite] using! h (fun b => if b = a then 1 else 0)

@[simp] theorem map_id (p : FiniteLaw α) : p.map id = p := by ext a; simp

theorem map_map (p : FiniteLaw α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  apply ext_expect
  intro h
  simp only [expect_map, Function.comp_apply]

theorem bind_map (p : FiniteLaw α) (K : α → FiniteLaw β) (f : β → γ) :
    (p.bind K).map f = p.bind (fun a => (K a).map f) := by
  apply ext_expect
  intro h
  simp only [expect_map, expect_bind]

theorem map_bind (p : FiniteLaw α) (f : α → β) (K : β → FiniteLaw γ) :
    (p.map f).bind K = p.bind (fun a => K (f a)) := by
  apply ext_expect
  intro h
  simp only [expect_map, expect_bind]

theorem bind_assoc (p : FiniteLaw α) (K : α → FiniteLaw β) (J : β → FiniteLaw γ) :
    (p.bind K).bind J = p.bind (fun a => (K a).bind J) := by
  apply ext_expect
  intro h
  simp only [expect_bind]

@[simp] theorem bind_const (p : FiniteLaw α) (q : FiniteLaw β) : p.bind (fun _ => q) = q := by
  apply ext_expect
  intro h
  simp [expect_bind]

def prod (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) where
  prob ab := p ab.1 * q ab.2
  nonneg ab := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total, q.total]

@[simp] theorem prod_apply (p : FiniteLaw α) (q : FiniteLaw β) (a : α) (b : β) :
    p.prod q (a, b) = p a * q b := rfl

theorem expect_prod (p : FiniteLaw α) (q : FiniteLaw β) (f : α × β → ℝ) :
    (p.prod q).expect f = p.expect (fun a => q.expect (fun b => f (a,b))) := by
  simp [expect, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

@[simp] theorem prod_fst (p : FiniteLaw α) (q : FiniteLaw β) : (p.prod q).map Prod.fst = p := by
  apply ext_expect
  intro f
  simp [expect_map, expect_prod]

@[simp] theorem prod_snd (p : FiniteLaw α) (q : FiniteLaw β) : (p.prod q).map Prod.snd = q := by
  apply ext_expect
  intro f
  simp [expect_map, expect_prod]

/-- A mixture parameter is explicitly constrained to the unit interval. -/
def mix (p q : FiniteLaw α) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : FiniteLaw α where
  prob a := t * p a + (1-t) * q a
  nonneg a := add_nonneg (mul_nonneg ht (p.nonneg a)) (mul_nonneg (by linarith) (q.nonneg a))
  total := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, p.total, q.total]

theorem expect_mix (p q : FiniteLaw α) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (f : α → ℝ) :
    (p.mix q t ht ht1).expect f = t * p.expect f + (1-t) * q.expect f := by
  simp [expect, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Conditioning is total. An impossible event uses the supplied normalized fallback. -/
def conditionWith (p : FiniteLaw α) (E : α → Prop) (fallback : FiniteLaw α) : FiniteLaw α :=
  if h : p.mass E = 0 then fallback else
    { prob := fun a => if E a then p a / p.mass E else 0
      nonneg := fun a => by
        split
        · exact div_nonneg (p.nonneg a) (p.mass_nonneg E)
        · exact le_rfl
      total := by
        have heq : (∑ a, if E a then p a / p.mass E else 0) = p.mass E / p.mass E := by
          conv_rhs => rw [mass, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro a _; by_cases ha : E a <;> simp [ha, mass]
        exact heq.trans (div_self h) }

/-- Multiplication by the conditioning mass eliminates every zero-row fallback. -/
theorem mass_mul_conditionWith (p : FiniteLaw α) (E : α → Prop) (fallback : FiniteLaw α) (a : α) :
    p.mass E * p.conditionWith E fallback a = if E a then p a else 0 := by
  by_cases h : p.mass E = 0
  · by_cases ha : E a
    · simp [conditionWith, h, ha, p.prob_zero_of_mass_zero h ha]
    · simp [h, ha]
  · by_cases ha : E a <;> simp [conditionWith, h, ha, mul_div_cancel₀]

def condition (p : FiniteLaw α) (E : α → Prop) : FiniteLaw α := p.conditionWith E p

theorem mass_mul_condition (p : FiniteLaw α) (E : α → Prop) (a : α) :
    p.mass E * p.condition E a = if E a then p a else 0 := p.mass_mul_conditionWith E p a

def fiber (p : FiniteLaw α) (f : α → β) (b : β) : FiniteLaw α := p.condition (fun a => f a = b)

theorem map_mul_fiber (p : FiniteLaw α) (f : α → β) (b : β) (a : α) :
    p.map f b * p.fiber f b a = if f a = b then p a else 0 := p.mass_mul_condition _ _

theorem bind_fiber (p : FiniteLaw α) (f : α → β) : (p.map f).bind (p.fiber f) = p := by
  ext a
  simp only [bind_apply, p.map_mul_fiber]
  simp

theorem fiber_map (p : FiniteLaw α) (f : α → β) (b : β) (hb : p.map f b ≠ 0) :
    (p.fiber f b).map f = pure b := by
  ext c
  apply mul_left_cancel₀ hb
  change p.map f b * (∑ a, if f a = c then p.fiber f b a else 0) = p.map f b * pure b c
  rw [Finset.mul_sum]
  simp only [mul_ite, mul_zero]
  have hpoint (a : α) :
      (if f a = c then p.map f b * p.fiber f b a else 0) =
        if b = c then (if f a = b then p a else 0) else 0 := by
    rw [p.map_mul_fiber]
    by_cases h₁ : f a = b <;> by_cases h₂ : b = c <;> simp_all [eq_comm]
  simp_rw [hpoint]
  by_cases hbc : b = c <;> simp [hbc, eq_comm, map_apply]

@[simp] theorem map_fst_apply (p : FiniteLaw (α × β)) (a : α) :
    p.map Prod.fst a = ∑ b, p (a,b) := by
  simp only [map_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · simp

@[simp] theorem map_snd_apply (p : FiniteLaw (α × β)) (b : β) :
    p.map Prod.snd b = ∑ a, p (a,b) := by
  simp only [map_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _; simp

end FiniteLaw
end GeneralizedKServer.UpperBound

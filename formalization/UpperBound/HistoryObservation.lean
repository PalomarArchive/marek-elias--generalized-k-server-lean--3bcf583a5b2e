module

public import UpperBound.BaselineTransfer

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite prefix observations and legal posterior supplies -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

instance Request.instFintype {k D : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] : Fintype (Request X D) :=
  Fintype.ofFinite _

instance BoundedHistory.instFintype {k D N : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] :
    Fintype (BoundedHistory X D N) := Fintype.ofFinite _

instance HorizonAlg.instFintype {k D N : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] (s : Config X) :
    Fintype (HorizonAlg s D N) := Fintype.ofFinite _

namespace FiniteLaw
theorem fiber_support {Ω O : Type*} [Fintype Ω] [Fintype O] (P : FiniteLaw Ω) (obs : Ω → O)
    (o : O) (ho : P.map obs o ≠ 0) (ω : Ω) (hω : P.fiber obs o ω ≠ 0) : P ω ≠ 0 ∧ obs ω = o := by
  have he : obs ω = o := by by_contra hn; exact hω (P.fiber_zero_off obs o ho ω hn)
  have hm := P.map_mul_fiber obs o ω
  rw [if_pos he] at hm
  exact ⟨fun hz => (mul_ne_zero ho hω) (hm.trans hz), he⟩
end FiniteLaw

namespace HistoryObservation
universe u v
variable {k D N : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]
variable {Ω : Type v} [Fintype Ω]

def obs (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N) (t : ℕ) (ω : Ω) :
    BoundedHistory X D N := ⟨(hist ω).take t, by simp only [List.length_take, hlen]; exact min_le_right _ _⟩

omit [∀ i, Fintype (X i)] [Fintype Ω] in
theorem refines (hist : Ω → List (Request X D)) (hlen : ∀ ω, (hist ω).length = N) (t : ℕ) :
    FiniteLaw.Refines (obs hist hlen t) (obs hist hlen (t + 1)) := by
  refine ⟨fun h => ⟨h.val.take t, (List.length_take_le' _ _).trans h.property⟩, ?_⟩
  funext ω
  apply Subtype.ext
  simp [obs, List.take_take]

def raw (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X) (h : List (Request X D)) : JointLaw X :=
  if hh : h.length ≤ N then P.conditionalLaw (obs hist hlen h.length) ⟨h, hh⟩ (Y h.length) else FiniteLaw.pure x₀

theorem raw_prefix (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X) (ω : Ω) (n : ℕ) (hn : n ≤ N) :
    raw x₀ P hist hlen Y ((hist ω).take n) = P.conditionalLaw (obs hist hlen n) (obs hist hlen n ω) (Y n) := by
  have he : ((hist ω).take n).length = n := by simp [hlen, Nat.min_eq_left hn]
  simp only [raw, he, dif_pos hn]
  rfl

theorem raw_service (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X)
    (hserve : ∀ ω, P ω ≠ 0 → ∀ h r, (h ++ [r]).IsPrefix (hist ω) → Serves (Y (h.length + 1) ω) r.options)
    (h : List (Request X D)) (r : Request X D) (hn : (h ++ [r]).length ≤ N)
    (ho : P.map (obs hist hlen (h ++ [r]).length) ⟨h ++ [r], hn⟩ ≠ 0) :
    servingMass (raw x₀ P hist hlen Y (h ++ [r])) r = 1 := by
  unfold raw
  rw [dif_pos hn]
  apply FiniteLaw.mass_one_of_support
  intro z hz
  obtain ⟨ω, hω, rfl⟩ := FiniteLaw.map_support _ _ z hz
  obtain ⟨hp, he⟩ := P.fiber_support _ _ ho ω hω
  have he' : (hist ω).take (h ++ [r]).length = h ++ [r] := congrArg Subtype.val he
  have hpre : (h ++ [r]).IsPrefix (hist ω) := by rw [← he']; exact List.take_prefix _ _
  simpa only [List.length_append, List.length_singleton] using! hserve ω hp h r hpre

def supply (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X) : List (Request X D) → JointLaw X :=
  LegalSupply.complete x₀ (raw x₀ P hist hlen Y)

theorem supply_service (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X) (h : List (Request X D)) (r : Request X D) :
    servingMass (supply x₀ P hist hlen Y (h ++ [r])) r = 1 := LegalSupply.service _ _ _ _

theorem supply_prefix (x₀ : Config X) (P : FiniteLaw Ω) (hist : Ω → List (Request X D))
    (hlen : ∀ ω, (hist ω).length = N) (Y : ℕ → Ω → Config X) (h₀ : ∀ ω, Y 0 ω = x₀)
    (hserve : ∀ ω, P ω ≠ 0 → ∀ h r, (h ++ [r]).IsPrefix (hist ω) → Serves (Y (h.length + 1) ω) r.options)
    (ω : Ω) (hω : P ω ≠ 0) (n : ℕ) (hn : n ≤ N) :
    supply x₀ P hist hlen Y ((hist ω).take n) = Features.posteriors P (obs hist hlen) Y ω n := by
  cases n with
  | zero =>
    simp only [List.take_zero, supply, LegalSupply.initial, Features.posteriors, FiniteLaw.conditionalLaw]
    have he : Y 0 = fun _ => x₀ := funext h₀
    rw [he, FiniteLaw.map_const]
  | succ n =>
    have hlen' : ((hist ω).take (n + 1)).length = n + 1 := by simp [hlen, Nat.min_eq_left hn]
    have hne : (hist ω).take (n + 1) ≠ [] := by intro he; simp [he] at hlen'
    have hex : ∃ h r, (hist ω).take (n + 1) = h ++ [r] := by
      generalize hv : (hist ω).take (n + 1) = l at *
      induction l using List.reverseRecOn with
      | nil => exact False.elim (hne rfl)
      | append_singleton h r _ => exact ⟨h, r, rfl⟩
    obtain ⟨h, r, he⟩ := hex
    have hhr : (h ++ [r]).length = n + 1 := by rw [← he]; exact hlen'
    have ho : P.map (obs hist hlen (h ++ [r]).length) ⟨h ++ [r], hhr ▸ hn⟩ ≠ 0 := by
      have hp := FiniteLaw.map_ne_zero P (obs hist hlen (n + 1)) ω hω
      have heo : obs hist hlen (n + 1) ω = ⟨h ++ [r], hhr ▸ hn⟩ := Subtype.ext he
      simpa only [hhr, heo] using! hp
    change LegalSupply.complete x₀ (raw x₀ P hist hlen Y) _ = _
    rw [he, LegalSupply.eq_raw _ _ _ _ (raw_service x₀ P hist hlen Y hserve h r (hhr ▸ hn) ho), ← he]
    exact raw_prefix x₀ P hist hlen Y ω (n + 1) hn

end HistoryObservation
end GeneralizedKServer.UpperBound

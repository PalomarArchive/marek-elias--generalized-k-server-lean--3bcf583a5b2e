module

public import UpperBound.CodedPools

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The actual geometric encoding is a function of the observed prefix -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem Refines.trans {Ω A B C : Type*} {a : Ω → A} {b : Ω → B} {c : Ω → C}
    (hab : Refines a b) (hbc : Refines b c) : Refines a c := by
  obtain ⟨f, rfl⟩ := hab
  obtain ⟨g, rfl⟩ := hbc
  exact ⟨f ∘ g, rfl⟩

theorem Refines.prefix {Ω O : Type*} (obs : ℕ → Ω → O)
    (href : ∀ t, Refines (obs t) (obs (t + 1))) (t n : ℕ) (ht : t ≤ n) : Refines (obs t) (obs n) := by
  induction n with
  | zero =>
    have he : t = 0 := by omega
    subst t
    exact ⟨id, rfl⟩
  | succ n ih =>
    by_cases he : t = n + 1
    · subst t; exact ⟨id, rfl⟩
    · exact (ih (by omega)).trans (href n)

end FiniteLaw
namespace ObservedCode
variable {Ω O : Type*} (obs : ℕ → Ω → O)
variable (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1)))

def past (n t : ℕ) : O → O := if h : t ≤ n then (FiniteLaw.Refines.prefix obs href t n h).choose else id

theorem past_spec (n t : ℕ) (ht : t ≤ n) (ω : Ω) : past obs href n t (obs n ω) = obs t ω := by
  rw [past, dif_pos ht]
  exact (congrFun (FiniteLaw.Refines.prefix obs href t n ht).choose_spec ω).symm

variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X] [Fintype X]

def poolHistory (A : ℕ → O → Fin P → X) (n : ℕ) (o : O) : ℕ → Fin P → X :=
  fun t => A t (past obs href n t o)

def encode (A : ℕ → O → Fin P → X) (n : ℕ) (o : O) : X → QuantizedPools.Target X P :=
  QuantizedPools.encode (poolHistory obs href A n o) n

def decode (A : ℕ → O → Fin P → X) (n : ℕ) (o : O) : QuantizedPools.Target X P → X :=
  QuantizedPools.decode (poolHistory obs href A n o) n

theorem encode_spec (A : ℕ → O → Fin P → X) (n : ℕ) (ω : Ω) (x : X) :
    encode obs href A n (obs n ω) x = QuantizedPools.encode (fun t => A t (obs t ω)) n x := by
  apply QuantizedPools.encode_causal
  intro t ht
  simp only [poolHistory, past_spec obs href n t ht ω]

theorem decode_spec (A : ℕ → O → Fin P → X) (n : ℕ) (ω : Ω) (p : QuantizedPools.Target X P) :
    decode obs href A n (obs n ω) p = QuantizedPools.decode (fun t => A t (obs t ω)) n p := by
  apply QuantizedPools.decode_causal
  intro t ht
  simp only [poolHistory, past_spec obs href n t ht ω]

end ObservedCode
end GeneralizedKServer.UpperBound

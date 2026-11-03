module

public import UpperBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Finite traces and offline minima

`Trace σ` stores precisely one serving configuration per request. Its initial
vertex is the explicit argument `s` of `Trace.cost`; there is no independent
comparator start. Lists make request deletion and shortcutting transparent.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound

universe u
variable {k D : ℕ} {X : Fin k → Type u}

@[ext] structure Trace (σ : List (Request X D)) where
  path : List (Config X)
  legal : List.Forall₂ (fun x r => Serves x r.options) path σ

theorem Trace.length {σ : List (Request X D)} (P : Trace σ) :
    P.path.length = σ.length := P.legal.length_eq

instance {σ : List (Request X D)} [∀ i, Finite (X i)] : Finite (Trace σ) := by
  classical
  letI : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  let encode : Trace σ → List.Vector (Config X) σ.length := fun P => ⟨P.path, P.length⟩
  exact Finite.of_injective encode (fun P Q h => Trace.ext (congrArg Subtype.val h))

def Trace.nil : Trace ([] : List (Request X D)) := ⟨[], .nil⟩

def Trace.cons {σ : List (Request X D)} (r : Request X D) (x : Config X)
    (hx : Serves x r.options) (P : Trace σ) : Trace (r :: σ) :=
  ⟨x :: P.path, .cons hx P.legal⟩

def Trace.append {σ τ : List (Request X D)} (P : Trace σ) (Q : Trace τ) : Trace (σ ++ τ) :=
  ⟨P.path ++ Q.path, List.rel_append P.legal Q.legal⟩

def Trace.take {σ : List (Request X D)} (P : Trace σ) (n : ℕ) : Trace (σ.take n) :=
  ⟨P.path.take n, List.forall₂_take n P.legal⟩

def responseTrace (s : Config X) : (σ : List (Request X D)) → Trace σ
  | [] => .nil
  | r :: σ => .cons r (response s r) (response_serves s r) (responseTrace s σ)

/-- Selecting the corresponding serving vertices when requests are deleted. -/
theorem Trace.exists_subtrace {σ τ : List (Request X D)} (h : σ.Sublist τ) (P : Trace τ) :
    ∃ Q : Trace σ, Q.path.Sublist P.path := by
  induction h with
  | slnil => exact ⟨P, .refl _⟩
  | @cons σ τ r h ih =>
    obtain ⟨x, xs, hx, hxs, heq⟩ := List.forall₂_cons_right_iff.mp P.legal
    obtain ⟨Q, hQ⟩ := ih ⟨xs, hxs⟩
    exact ⟨Q, heq ▸ hQ.cons x⟩
  | @cons_cons σ τ r h ih =>
    obtain ⟨x, xs, hx, hxs, heq⟩ := List.forall₂_cons_right_iff.mp P.legal
    obtain ⟨Q, hQ⟩ := ih ⟨xs, hxs⟩
    exact ⟨Trace.cons r x hx Q, heq ▸ hQ.cons₂ x⟩

def historyPositions (pos : List (Request X D) → Config X) (σ : List (Request X D)) :
    List (Config X) := (List.range σ.length).map fun t => pos (σ.take (t + 1))

@[simp] theorem historyPositions_nil (pos : List (Request X D) → Config X) :
    historyPositions pos [] = [] := rfl

theorem historyPositions_snoc (pos : List (Request X D) → Config X)
    (hist : List (Request X D)) (r : Request X D) :
    historyPositions pos (hist ++ [r]) = historyPositions pos hist ++ [pos (hist ++ [r])] := by
  unfold historyPositions
  simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro t ht
    rw [List.take_append_of_le_length (by have := List.mem_range.mp ht; omega)]
  · rw [show hist.length + 1 = (hist ++ [r]).length by simp, List.take_length]

def onlineTrace {s : Config X} (A : OnlineAlg s D) (σ : List (Request X D)) : Trace σ where
  path := historyPositions A.pos σ
  legal := by
    induction σ using List.reverseRecOn with
    | nil => exact .nil
    | append_singleton hist r ih =>
      rw [historyPositions_snoc]
      exact List.rel_append ih (.cons (A.legal hist r) .nil)

def HorizonAlg.extend {s : Config X} {T : ℕ} (A : HorizonAlg s D T) : OnlineAlg s D where
  pos hist := if h : hist.length ≤ T then A.pos ⟨hist, h⟩ else (followRequests s).pos hist
  initial := by simp [A.initial]
  legal hist r := by
    split
    · exact A.legal hist r _
    · exact (followRequests s).legal hist r

@[simp] theorem HorizonAlg.extend_pos {s : Config X} {T : ℕ} (A : HorizonAlg s D T)
    (hist : List (Request X D)) (h : hist.length ≤ T) :
    A.extend.pos hist = A.pos ⟨hist, h⟩ := by simp [HorizonAlg.extend, h]

section Metric
variable [∀ i, MetricSpace (X i)]

def Trace.cost {σ : List (Request X D)} (P : Trace σ) (s : Config X) : ℝ :=
  travelCost s P.path

theorem Trace.cost_nonneg {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    0 ≤ P.cost s := travelCost_nonneg _ _

omit [∀ i, MetricSpace (X i)] in
theorem historyPositions_end (pos : List (Request X D) → Config X) (σ : List (Request X D)) :
    travelEnd (pos []) (historyPositions pos σ) = pos σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist r ih =>
    rw [historyPositions_snoc]
    rw [travelEnd_append]
    rfl

theorem historyPositions_cost (pos : List (Request X D) → Config X) (σ : List (Request X D)) :
    travelCost (pos []) (historyPositions pos σ) = historyCost pos σ := by
  induction σ using List.reverseRecOn with
  | nil => simp [travelCost]
  | append_singleton hist r ih =>
    rw [historyPositions_snoc, travelCost_append, historyPositions_end, ih, historyCost_snoc]
    simp [travelCost]

theorem onlineTrace_cost {s : Config X} (A : OnlineAlg s D) (σ : List (Request X D)) :
    (onlineTrace A σ).cost s = algCost A σ := by
  change travelCost s (historyPositions A.pos σ) = historyCost A.pos σ
  simpa only [A.initial] using! historyPositions_cost A.pos σ

theorem algCost_nonneg {s : Config X} (A : OnlineAlg s D) (σ : List (Request X D)) :
    0 ≤ algCost A σ := by rw [← onlineTrace_cost]; exact Trace.cost_nonneg _ _

theorem algCost_prefix {s : Config X} (A : OnlineAlg s D) (σ τ : List (Request X D)) :
    algCost A σ ≤ algCost A (σ ++ τ) := by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ r ih =>
    change historyCost A.pos σ ≤ historyCost A.pos (σ ++ (τ ++ [r]))
    rw [← List.append_assoc, historyCost_snoc]
    exact ih.trans (le_add_of_nonneg_right (d1_nonneg _ _))

def HorizonAlg.cost {s : Config X} {T : ℕ} (A : HorizonAlg s D T)
    (hist : List (Request X D)) (_h : hist.length ≤ T) : ℝ := algCost A.extend hist

theorem OnlineAlg.restrict_cost {s : Config X} (A : OnlineAlg s D) {T : ℕ}
    (hist : List (Request X D)) (h : hist.length ≤ T) :
    (A.restrict T).cost hist h = algCost A hist := by
  unfold HorizonAlg.cost algCost historyCost
  apply Finset.sum_congr rfl
  intro t _
  rw [HorizonAlg.extend_pos _ (hist.take t) (by simp only [List.length_take]; omega),
    HorizonAlg.extend_pos _ (hist.take (t + 1)) (by simp only [List.length_take]; omega)]
  rfl

/-- The comparison is against the same prescribed start, without an additive term. -/
def StrictCompetitive {s : Config X} (A : OnlineAlg s D) (c : ℝ) : Prop :=
  ∀ (σ : List (Request X D)) (P : Trace σ), algCost A σ ≤ c * P.cost s

/-- A horizon policy must satisfy the bound on every prefix through its horizon. -/
def HorizonAlg.StrictCompetitive {s : Config X} {T : ℕ} (A : HorizonAlg s D T) (c : ℝ) : Prop :=
  ∀ (σ : List (Request X D)) (h : σ.length ≤ T) (P : Trace σ), A.cost σ h ≤ c * P.cost s

def costs (s : Config X) (σ : List (Request X D)) : Set ℝ :=
  {c | ∃ P : Trace σ, c = P.cost s}

/-- Defined for arbitrary metrics; finite-coordinate attainment is proved below. -/
def optCost (s : Config X) (σ : List (Request X D)) : ℝ := sInf (costs s σ)

private theorem costs_nonempty (s : Config X) (σ : List (Request X D)) :
    (costs s σ).Nonempty := ⟨_, responseTrace s σ, rfl⟩

private theorem costs_bddBelow (s : Config X) (σ : List (Request X D)) :
    BddBelow (costs s σ) := by
  refine ⟨0, ?_⟩
  rintro c ⟨P, rfl⟩
  exact P.cost_nonneg s

theorem optCost_le_trace (s : Config X) {σ : List (Request X D)} (P : Trace σ) :
    optCost s σ ≤ P.cost s := csInf_le (costs_bddBelow s σ) ⟨P, rfl⟩

theorem le_optCost (s : Config X) {σ : List (Request X D)} {c : ℝ}
    (h : ∀ P : Trace σ, c ≤ P.cost s) : c ≤ optCost s σ := by
  apply le_csInf (costs_nonempty s σ)
  rintro a ⟨P, rfl⟩
  exact h P

theorem optCost_nonneg (s : Config X) (σ : List (Request X D)) : 0 ≤ optCost s σ :=
  le_optCost s fun P => P.cost_nonneg s

def stationaryTrace (s : Config X) (σ : List (Request X D))
    (h : ∀ r ∈ σ, Serves s r.options) : Trace σ where
  path := List.replicate σ.length s
  legal := by
    induction σ with
    | nil => exact .nil
    | cons r σ ih => exact .cons (h r (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem stationaryTrace_cost (s : Config X) (σ : List (Request X D))
    (h : ∀ r ∈ σ, Serves s r.options) : (stationaryTrace s σ h).cost s = 0 := by
  change travelCost s (List.replicate σ.length s) = 0
  have hz (n : ℕ) : travelCost s (List.replicate n s) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, travelCost, ih]
  exact hz _

theorem optCost_zero_of_served (s : Config X) (σ : List (Request X D))
    (h : ∀ r ∈ σ, Serves s r.options) : optCost s σ = 0 := by
  apply le_antisymm _ (optCost_nonneg s σ)
  exact (optCost_le_trace s (stationaryTrace s σ h)).trans_eq (stationaryTrace_cost s σ h)

@[simp] theorem optCost_nil (s : Config X) : optCost s ([] : List (Request X D)) = 0 :=
  le_antisymm (optCost_le_trace s Trace.nil) (optCost_nonneg s [])

theorem optCost_attained [∀ i, Finite (X i)] (s : Config X) (σ : List (Request X D)) :
    ∃ P : Trace σ, optCost s σ = P.cost s := by
  classical
  letI := Fintype.ofFinite (Trace σ)
  obtain ⟨P, _, hP⟩ := Finset.exists_min_image Finset.univ (fun P : Trace σ => P.cost s)
    ⟨responseTrace s σ, Finset.mem_univ _⟩
  exact ⟨P, le_antisymm (optCost_le_trace s P) (le_optCost s fun Q => hP Q (Finset.mem_univ Q))⟩

theorem optCost_sublist (s : Config X) {σ τ : List (Request X D)} (h : σ.Sublist τ) :
    optCost s σ ≤ optCost s τ := by
  apply le_optCost
  intro P
  obtain ⟨Q, hQ⟩ := P.exists_subtrace h
  exact (optCost_le_trace s Q).trans (travelCost_sublist s hQ)

theorem optCost_prefix (s : Config X) (σ τ : List (Request X D)) :
    optCost s σ ≤ optCost s (σ ++ τ) := optCost_sublist s (List.sublist_append_left _ _)

/-- A nonempty word can be extended by repeating its final request at no cost. -/
theorem Trace.padLast {σ : List (Request X D)} {r : Request X D}
    (P : Trace (σ ++ [r])) (s : Config X) (n : ℕ) :
    ∃ Q : Trace ((σ ++ [r]) ++ List.replicate n r), Q.cost s = P.cost s := by
  have hd := List.forall₂_drop_append P.path σ [r] P.legal
  obtain ⟨x, xs, hx, hxs, heq⟩ := List.forall₂_cons_right_iff.mp hd
  have hxs0 : xs = [] := List.forall₂_nil_right_iff.mp hxs
  subst xs
  have hp : P.path = P.path.take σ.length ++ [x] := by
    rw [← heq, List.take_append_drop]
  let R : Trace (List.replicate n r) :=
    ⟨List.replicate n x, by
      induction n with
      | zero => exact .nil
      | succ n ih => exact .cons hx ih⟩
  refine ⟨P.append R, ?_⟩
  change travelCost s (P.path ++ List.replicate n x) = travelCost s P.path
  rw [travelCost_append]
  have hend : travelEnd s P.path = x := by rw [hp, travelEnd_append]; rfl
  rw [hend]
  have hzero : travelCost x (List.replicate n x) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, travelCost, ih]
  rw [hzero, add_zero]

theorem optCost_padLast (s : Config X) (σ : List (Request X D)) (r : Request X D) (n : ℕ) :
    optCost s ((σ ++ [r]) ++ List.replicate n r) = optCost s (σ ++ [r]) := by
  apply le_antisymm _ (optCost_prefix s _ _)
  apply le_optCost
  intro P
  obtain ⟨Q, hQ⟩ := P.padLast s n
  exact (optCost_le_trace s Q).trans_eq hQ

theorem strictCompetitive_iff_optCost {s : Config X} (A : OnlineAlg s D) (c : ℝ) (hc : 0 ≤ c) :
    StrictCompetitive A c ↔ ∀ σ, algCost A σ ≤ c * optCost s σ := by
  constructor
  · intro bound σ
    rcases eq_or_lt_of_le hc with hzero | hpos
    · simpa [← hzero] using! bound σ (responseTrace s σ)
    · have h : algCost A σ / c ≤ optCost s σ := by
        apply le_optCost
        intro P
        exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using! bound σ P)
      exact (div_le_iff₀ hpos).mp h |>.trans_eq (mul_comm _ _)
  · intro bound σ P
    exact (bound σ).trans (mul_le_mul_of_nonneg_left (optCost_le_trace s P) hc)

theorem strictCompetitive_zero_cost {s : Config X} {A : OnlineAlg s D} {c : ℝ}
    (hA : StrictCompetitive A c) {σ : List (Request X D)}
    (P : Trace σ) (hP : P.cost s = 0) : algCost A σ = 0 := by
  exact le_antisymm (by simpa [hP] using! hA σ P) (algCost_nonneg A σ)

theorem strictCompetitive_zero_optimum {s : Config X} {A : OnlineAlg s D} {c : ℝ}
    (hc : 0 ≤ c) (hA : StrictCompetitive A c) {σ : List (Request X D)}
    (hσ : optCost s σ = 0) : algCost A σ = 0 := by
  have h := (strictCompetitive_iff_optCost A c hc).mp hA σ
  exact le_antisymm (by simpa [hσ] using! h) (algCost_nonneg A σ)

theorem horizon_strictCompetitive_iff_optCost {s : Config X} {T : ℕ}
    (A : HorizonAlg s D T) (c : ℝ) (hc : 0 ≤ c) :
    A.StrictCompetitive c ↔
      ∀ (σ : List (Request X D)) (h : σ.length ≤ T), A.cost σ h ≤ c * optCost s σ := by
  constructor
  · intro bound σ hσ
    rcases eq_or_lt_of_le hc with hzero | hpos
    · simpa [← hzero] using! bound σ hσ (responseTrace s σ)
    · have h : A.cost σ hσ / c ≤ optCost s σ := by
        apply le_optCost
        intro P
        exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using! bound σ hσ P)
      exact (div_le_iff₀ hpos).mp h |>.trans_eq (mul_comm _ _)
  · intro bound σ hσ P
    exact (bound σ hσ).trans (mul_le_mul_of_nonneg_left (optCost_le_trace s P) hc)

/-- Recursively charged movement equals the usual sum over consecutive vertices. -/
theorem travelCost_ofFn (n : ℕ) (p : Fin (n + 1) → Config X) :
    travelCost (p 0) (List.ofFn fun t : Fin n => p t.succ) =
      ∑ t : Fin n, d1 (p t.castSucc) (p t.succ) := by
  induction n with
  | zero => simp [travelCost]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simpa only [travelCost] using! congrArg (fun z => d1 (p 0) (p 1) + z)
      (ih (fun t => p t.succ))

def Trace.ofVertices (σ : List (Request X D)) (p : Fin (σ.length + 1) → Config X)
    (hp : ∀ t : Fin σ.length, Serves (p t.succ) (σ.get t).options) : Trace σ where
  path := List.ofFn fun t : Fin σ.length => p t.succ
  legal := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i h₁ h₂
    simpa using! hp ⟨i, h₂⟩

theorem Trace.ofVertices_cost (s : Config X) (σ : List (Request X D))
    (p : Fin (σ.length + 1) → Config X) (h₀ : p 0 = s)
    (hp : ∀ t : Fin σ.length, Serves (p t.succ) (σ.get t).options) :
    (Trace.ofVertices σ p hp).cost s = ∑ t : Fin σ.length, d1 (p t.castSucc) (p t.succ) := by
  simpa only [Trace.cost, Trace.ofVertices, h₀] using! travelCost_ofFn σ.length p

def Trace.vertices {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    Fin (σ.length + 1) → Config X := Fin.cases s (fun t => P.path.get (Fin.cast P.length.symm t))

omit [∀ i, MetricSpace (X i)] in
@[simp] theorem Trace.vertices_zero {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    P.vertices s 0 = s := rfl

omit [∀ i, MetricSpace (X i)] in
theorem Trace.vertices_legal {σ : List (Request X D)} (P : Trace σ) (s : Config X)
    (t : Fin σ.length) : Serves (P.vertices s t.succ) (σ.get t).options :=
  P.legal.get (by rw [P.length]; exact t.isLt) t.isLt

omit [∀ i, MetricSpace (X i)] in
theorem Trace.ofVertices_vertices {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    Trace.ofVertices σ (P.vertices s) (P.vertices_legal s) = P := by
  apply Trace.ext
  apply List.ext_getElem
  · simp [Trace.ofVertices, P.length]
  · intro i h₁ h₂
    simp [Trace.ofVertices, Trace.vertices, List.get_eq_getElem]

theorem Trace.cost_eq_sum {σ : List (Request X D)} (P : Trace σ) (s : Config X) :
    P.cost s = ∑ t : Fin σ.length, d1 (P.vertices s t.castSucc) (P.vertices s t.succ) := by
  have h := Trace.ofVertices_cost s σ (P.vertices s) (P.vertices_zero s) (P.vertices_legal s)
  rwa [P.ofVertices_vertices s] at h

end Metric
end GeneralizedKServer.UpperBound

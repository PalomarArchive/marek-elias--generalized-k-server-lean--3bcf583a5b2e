# Lean formalizations

Palomar submission materials are described in [`PALOMAR.md`](PALOMAR.md).
[`Challenge.lean`](Challenge.lean) independently states the three advertised
theorems; [`Solution.lean`](Solution.lean) imports their completed proofs.
The Challenge's three intentional statement holes are excluded from proof audits.

The lower bound is complete (Milestones 1–5). The upper bound has completed
**checkpoints 1–8: model, offline optimum, lazification, constants, target
statement, finite probability/transport, ultrametric selection finiteness, the
common-moment selector, both causal conversion bounds, the posterior tracker,
moving-pool retraction, fixed finite ultrametric encoding and decoding, transfer,
finite minimax, deterministic replay, budget/horizon removal, balanced parameters,
exact finite restriction, and arbitrary-space compactness**.
Theorem 3.1 is proved unconditionally in
[`Finiteness.lean`](UpperBound/Finiteness.lean), including the explicit `F(k,D)`
bound, empty requests, and separate labels at zero source distance.
[`Checkpoint4.lean`](UpperBound/Checkpoint4.lean) exports the actual converter
and its `C_U` and `C_R` movement bounds, with no construction contracts or
additive cost. [`Checkpoint5.lean`](UpperBound/Checkpoint5.lean) exports the
terminating tracker, heavy-point coverage, and its full replacement-cost bound
against hidden movement, with the proved coefficient `B(θ) < M` and zero additive
term. [`Checkpoint6.lean`](UpperBound/Checkpoint6.lean) exports the fixed-target
geometry and a certificate for one actual projected and encoded process: full
posterior, near-service, common start, and expected movement. The quantizer,
single-linkage hierarchy, code stability, change budget, and ordered decoder
are all constructed and proved.
[`Checkpoint7.lean`](UpperBound/Checkpoint7.lean) proves `baseline_finite`
unconditionally: a single deterministic, horizon-free policy is strictly
`C(k,D)`-competitive against every original-server trace from the same start.
It also exports the lazy version and the finite-ultrametric corollary with factor
`1024*k^2*4^k*m^3`. The minimax and restart arguments are proved in Lean, including
zero-probability histories, zero optimum, rejected responses, and return costs.
[`Checkpoint8.lean`](UpperBound/Checkpoint8.lean) proves `self_contained_finite`,
`self_contained_arbitrary`, and `baseline_arbitrary`. The balanced parameters give
the improved factor `fsc(k)` for standard requests. The unrestricted offline
optimum is attained and equals the optimum on every restriction containing the
start and offered points. Finite-action compactness yields one lazy policy on
arbitrary metric spaces, without extra hypotheses on those spaces.
[`StandardCorollaries.lean`](UpperBound/StandardCorollaries.lean) exports
`fsc_standard_weighted`, with explicit tuple-request histories and positive
weighted movement costs against the same original servers and start.
This is mathematical existence with exact reals; rational executable extraction
is outside the agreed scope.
In particular, the refined finite-space horizon-removal proof also uses
finite-action compactness. A causal strategy is proved to exist; computability
of that strategy on encoded finite rational inputs has not been formalized.
See [`PROGRESS.md`](PROGRESS.md) for the upper-bound declarations, source mapping,
design decisions, validation, and separate optional branches.
The latest [full audit against the public statement note](PROGRESS.md#full-audit-against-the-public-statement-note-3-november-2026)
records the exact statement hashes, theorem correspondence, proof-chain review,
fresh compilation and independent kernel checks. To repeat the fresh compilation
without using the project's compiled cache, run
`python3 formalization/scripts/fresh-proof-check.py` from the repository root.

## Tower lower bound: Milestones 1–5

This project proves the deterministic lower bound of Theorem 1 and its
finite-support strengthening in the public
[statement note](../docs/results.pdf). The original private manuscript
`tower_exposition.pdf` and five-milestone planning PDF are not distributed.
The namespace is `GeneralizedKServer.TowerLowerBound`; the entry point is
[`TowerLowerBound.lean`](TowerLowerBound.lean).

The public theorems are in [`LowerBound.lean`](TowerLowerBound/LowerBound.lean).
They instantiate the recursive construction, without an assumed certificate or
geometric hypothesis. The finite supports are fixed before the algorithm and its
additive constant. On full lines the lower threshold is `H k` for `k ≥ 2`, and
at least `tower k` for `k ≥ 3`, with `tower 0 = 1` and `tower (j+1) = 2^tower j`.

## Build and audit

The toolchain is **Lean 4.35.0-rc2**. Mathlib is pinned to commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55` (the `v4.35.0-rc2` release);
`lake-manifest.json` also pins every transitive dependency.

With the Lean toolchain available through elan, a clean checkout can be built with:

```bash
cd formalization
lake exe cache get
bash check.sh
```

`check.sh` runs `lake build` and the ten audits `Audit.lean`, `UpperAudit.lean`,
`CombinedAudit.lean`, `CoreAudit.lean`, `SupportAudit.lean`,
`RefinedFinitenessAudit.lean`, `RefinedOnlineAudit.lean`, `RefinedTowerAudit.lean`,
`RefinedFinalAudit.lean`, and `ConventionAudit.lean`. The conventional-semantics
audit expands the lower bound with arbitrary additive constants chosen after
the finite metric and policy, and both upper bounds against unrestricted arrays
of original-server positions, using literal tuple histories and movement sums.
The combined audit interprets the upper-bound policy
in the lower-bound real-line model and proves exact agreement of online and
offline costs. It also derives `H(k) ≤ fsc(k)` from the two algorithmic theorems.
The script also recognizes a
repository-local toolchain at `../.tools/lean-4.35.0-rc2-linux`. Local toolchain files
and `.lake` caches are ignored by Git. This project's dependency copies and build
outputs are independent of `~/codex/2026_DP-cut`; that repository is unchanged.

## Deterministic tower-height refinement: checkpoints 1–6 complete

The coordinate-core algebra of Lemma 2.1 in the private manuscript
`tower_height_refinement.pdf` (not distributed) is formalized in
[`CoordinateCore.lean`](UpperBound/CoordinateCore.lean) and
[`CoreRestriction.lean`](UpperBound/CoreRestriction.lean).
The core's universal-fiber characterization uses infinite coordinate alphabets.
Intersection, coordinate-image and canonicalization identities are proved from
the flat operations; the semantic image theorem requires coordinatewise
surjectivity. Restriction to `Fin I.card` preserves canonical components and
identifies exact-support components with zero-dimensional components of the core.
At request leaves, taking the core simply removes literals outside `I`.

[`CoreAudit.lean`](CoreAudit.lean) checks the statements, boundary cases, nine
construction dependencies and permitted axioms. The full upper-namespace audit
also covers both new modules.

Checkpoint 2 formalizes the partial-standard expression class in
[`StandardRelations.lean`](UpperBound/StandardRelations.lean), the exact recurrence
in [`SupportRecurrence.lean`](UpperBound/SupportRecurrence.lean), and Theorem 3.1 in
[`SupportBounds.lean`](UpperBound/SupportBounds.lean). Every exact support `I` has
at most `b I.card` components, independently of the ambient dimension; there are
at most `Nat.choose k s * b s` components of dimension `k-s`. The defining sums
and products and the values `b 1 = 1`, `b 2 = 20`, and
`b 3 = 3972 * 2^243 - 3969 < 2^255` are verified.
[`SupportAudit.lean`](SupportAudit.lean) checks the statements, nonvacuity of the
expression class, its one-literal restriction, and 14 construction dependencies.

Checkpoint 3 proves Corollary 3.2 in
[`RefinedFiniteness.lean`](UpperBound/RefinedFiniteness.lean): every infeasible
partial-standard request family has an infeasible subfamily of at most
`F k = (H k)^(H k)` labels, where `H k` is exactly the product in equation (8).
[`SupportProfiles.lean`](UpperBound/SupportProfiles.lean) supplies the bounded
profile and strict rank laws; [`StandardRelationWitness.lean`](UpperBound/StandardRelationWitness.lean)
instantiates the shared hierarchy proof in `RelationWitness.lean`. This preserves
pins, empty requests, repeated locations and pseudometric zero distances. Targets
need not be finite; selections are defined on the entire source. The equivalent
local-to-global theorem is also proved.
[`RefinedFinitenessAudit.lean`](RefinedFinitenessAudit.lean) independently expands
the endpoint and checks 15 construction dependencies and permitted axioms.

Checkpoint 4 connects the improved finiteness theorem to the actual online
construction. [`RefinedSelector.lean`](UpperBound/RefinedSelector.lean) constructs
one selector for justified partial-standard crosses and initialization pins.
[`StandardHistory.lean`](UpperBound/StandardHistory.lean) proves preservation
under prefixes, literal retention and coordinate coding. The generic movement
proofs now use the selector's geometry independently of its service class;
[`RefinedTransfer.lean`](UpperBound/RefinedTransfer.lean) applies those same
Bayesian and deterministic conversion estimates to the new selector.

[`RefinedParameters.lean`](UpperBound/RefinedParameters.lean) verifies the exact
parameters `q = 6*F*k+1`, `M = 4^q`, `m = 2*F*q*(1+2*F)^k` and
`fnew = 163840000*M^6*k^2*4^k*m^3`, for `F = SupportRecurrence.F k` and positive
`k`. [`RefinedClosure.lean`](UpperBound/RefinedClosure.lean) removes the prior,
replays deterministically, and removes the horizon by finite-action compactness.
[`refined_finite_standard`](UpperBound/RefinedFinite.lean) gives one lazy,
strictly `fnew`-competitive policy on finite metric spaces, from any prescribed
start, for all tuple histories. The more general `refined_finite` endpoint covers
partial-standard histories. No online construction certificate is assumed.
[`RefinedOnlineAudit.lean`](RefinedOnlineAudit.lean) checks literal statements,
25 construction dependencies, and independence from the old finiteness bound.

Checkpoint 5 proves the numerical tower-height comparison. For `r ≥ 3`,
[`SupportGrowth.lean`](UpperBound/SupportGrowth.lean) establishes
`b r ≤ 2^(b (r-1)^2)`. [`RefinedTower.lean`](UpperBound/RefinedTower.lean) proves
`(b k)^3 ≤ tower(k+2)`, `(H k)^3 ≤ tower(k+2)^2`, and `(F k)^2 ≤ tower(k+3)`
for `k ≥ 2`. These are integer forms of equation (9), with the shared convention
`tower 0 = 1` and `tower (n+1) = 2^(tower n)`.
[`RefinedFactor.lean`](UpperBound/RefinedFactor.lean) proves
`fnew k ≤ 2^(100*F k*k) ≤ 2^((F k)^2) ≤ tower(k+4)` for the exact checkpoint 4
factor. The proof uses integer powers and a certified binary-length bound;
no floating-point estimates or real-logarithm assumptions enter it.
[`RefinedTowerFinite.lean`](UpperBound/RefinedTowerFinite.lean) exports the resulting
strict, lazy, horizon-independent `tower(k+4)` guarantee on finite metric spaces.
[`RefinedTowerAudit.lean`](RefinedTowerAudit.lean) checks the numerical formulas,
tower convention, policy semantics and 18 construction dependencies.

Checkpoint 6 completes the arbitrary-space and positive-weight export.
[`StandardRestriction.lean`](UpperBound/StandardRestriction.lean) proves that
finite restrictions preserve the partial-standard request class in both directions.
[`RefinedCompactness.lean`](UpperBound/RefinedCompactness.lean) preserves the exact
offline optimum and uses finite-action compactness to obtain one policy on
arbitrary coordinate metric spaces. No compactness, boundedness, countability,
or finiteness of those spaces is assumed.

The main endpoint is
[`refined_tower_standard_weighted`](UpperBound/RefinedWeighted.lean): for `k ≥ 2`,
arbitrary metrics, arbitrary positive movement weights and any prescribed start,
one lazy deterministic policy is strictly `tower(k+4)`-competitive for all tuple
histories and all original-server comparison traces. No construction certificate
or online conversion theorem is assumed. The same module exports the exact
`fnew` bound, partial-standard versions, and the diagonal weighted-k-server
specialization `refined_tower_weighted_servers` on a common metric space.
[`RefinedFinalAudit.lean`](RefinedFinalAudit.lean) checks literal weighted semantics,
32 construction dependencies and the absence of old-bound endpoint dependencies.
The combined-model audit also translates the refined theorem to the lower-bound
model and compares their actual algorithmic statements.

`Challenge.lean` and `comparator.json` now include this refined theorem as a third
independent submission claim. Randomized results remain outside scope; probability
laws are used internally in the deterministic proof. The results use exact real
arithmetic and classical choice, without a rational-executable extraction claim.

## Semantics and statement (F)

[`Model.lean`](TowerLowerBound/Model.lean) defines `Config k = Fin k → ℝ`, requests,
and the explicit movement cost `d1 x y = ∑ i, |x i - y i|`. No metric instance on
function types is used. An `OnlineAlg` maps finite request histories to positions,
starts at zero, and serves the last request of every nonempty history. It may
use unlimited memory and arbitrary real positions; there is no computability
restriction. Dependence on a finite history enforces causality.

A `Trace σ` contains exactly `σ.length + 1` designated configurations. Its
feasibility requires the initial configuration to be zero and each subsequent
configuration to serve the corresponding request. Support membership is a
separate predicate. `onlineTrace_feasible` and `onlineTrace_cost` connect traces
to online histories. `endpoint_cost_le_travelCost` justifies replacing extra
within-request movements by their endpoints.

`Competitive A c` says that some real additive constant bounds the online cost
against **every feasible comparison trace**. [`Optimum.lean`](TowerLowerBound/Optimum.lean)
proves equivalence with the usual full-line OPT formulation for `c ≥ 0`, using
an infimum rather than assuming it is attained. It also proves that supported
traces form a finite family, that a feasible supported trace exists for supported
requests when `k > 0`, and that a minimum is attained. `CompetitiveOn` is the
finite-support analogue, equivalent to the bound using `finiteOptCost`.

[`Target.lean`](TowerLowerBound/Target.lean) records (F) exactly as the proposition
`FiniteSupportLowerBound k ε`:

1. Choose finite sets `M i` containing zero.
2. For every full-line algorithm `A`, every `c ≥ 0` with
   `c < (H k : ℝ) / (1 + ε)`, and every real `β`, produce a finite request list
   and an offline trace.
3. All requests and all offline positions, including the initial position, lie
   in the chosen supports. The offline trace is feasible and
   `c * P.cost + β < algCost A σ`.

Thus the supports are fixed before the algorithm, ratio and additive constant.
The witnesses may depend on all three. The target does not constrain the original
algorithm to the supports, make any assertion at equality, or claim that one
support works for every positive `ε`. The public `finite_support_lower_bound`
establishes this proposition under `2 ≤ k` and `0 < ε`.

[`Counts.lean`](TowerLowerBound/Counts.lean) supplies the symbolic recurrences
`N`, `tower`, and `H`, with natural subtraction as in the plan, and their required
positivity. The cardinality theorem for `N` is in `Labels.lean`; the symbolic
tower-growth theorem is in `TowerGrowth.lean`.

## Proved interfaces

[`Lazification.lean`](TowerLowerBound/Lazification.lean) constructs the causal
simulation, with ties broken by the **least** serving coordinate. It proves:

| Declaration | Contract |
| --- | --- |
| `lazify_legal` | Every request is served. |
| `lazy_stationary` | No movement on an already served request. |
| `lazy_step` | An unserved request moves exactly one coordinate to its requested point. |
| `lazify_isLazy` | The combined lazy-algorithm specification. |
| `lazyNext_potential` | One-step inequality (L), using potential `d1 lazy simulated`. |
| `lazify_cost_potential` | Telescoped cost-plus-potential bound. |
| `lazify_cost_le`, `lazify_prefix_cost_le` | Domination for every history and every prefix. |
| `lazy_support`, `lazy_trace_support` | Supported requests and zero starts imply supported lazy positions. |

[`Certificate.lean`](TowerLowerBound/Certificate.lean) defines
`FinitePrefixCertificate A M h η C ν`. For every length `n`, it requires a request
list of length `n`, online cost at least `n * ν`, and `h` feasible supported
comparisons with total cost at most `(1 + η) * algCost A σ + C`.

`finite_prefix_certificate_defeats_competitive` proves the required violating
trace for every `β`, assuming `h > 0`, `ν > 0`, `c ≥ 0`, and
`c * (1 + η) < h`. It uses finite averaging and the Archimedean property.
`not_competitive_of_certificate` refutes competitiveness, and
`lazy_certificate_defeats_original` transfers the same witness to the original
algorithm through prefix cost domination. None assumes that a block finishes.

The numerical interface needs a certificate at each length; it does not require
the chosen lists at different lengths to be consistent prefixes. The actual
construction has this stronger property, proved by `interactionRequests_snoc`.

`UniformLazyCertificates k ε` fixes **all** of `M`, `η`, `C`, and `ν` before
introducing the algorithm, with `0 ≤ η ≤ ε` and `ν > 0`.
`uniform_certificates_imply_finite_support_lower_bound` proves (F) from this
explicit contract. `finite_support_target_not_competitive` derives the full-line
noncompetitiveness conclusion at the fixed threshold from (F).

## Combinatorial construction (Milestone 2)

[`Digits.lean`](TowerLowerBound/Digits.lean) uses `Bits n = Fin n → Bool` with
zero-based digits. `flipAt s` sets digits below `s` to false, flips `s`, and keeps
digits above it. `topDiff x y h` takes an explicit proof `h : x ≠ y`; it returns
the greatest differing index, proves that this digit differs, and proves that
all higher digits agree. It has no sentinel value for equal strings.

[`Labels.lean`](TowerLowerBound/Labels.lean) defines
`Label 0 = PUnit` and `Label (d + 1) = Label d × Bits (N d)`. It proves
`label_card : Fintype.card (Label d) = N d` and fixes the equivalence
`κ d : Label d ≃ Fin (N d)` once globally. `labelEquivCoords` is a proved
equivalence with the dependent product `(i : Fin d) → Bits (N i.val)`.
The coordinate API includes `labelCoord`, `labelOfCoords`, `labelZero`,
prefix restriction `labelRestrict`, and single-helper update `labelUpdate`,
with inverse, restriction-composition, and coordinate-update laws.

[`ComparisonMap.lean`](TowerLowerBound/ComparisonMap.lean) implements the actual
recursive `request` and `phi` maps of Definition 5.1. When the top strings agree,
the effective comparison label is the original lower label. Otherwise it is
`(κ d).symm (topDiff a.2 b.2 h)`. This effective label, rather than the original
lower label, is used in the recursive service proof.

| Source | Declaration | Checked content |
| --- | --- | --- |
| Label counts | `bits_card`, `label_card` | The stated powers of two and recursive count `N`. |
| Highest changed bit | `topDiff_ne`, `topDiff_above`, `topDiff_flipAt` | The highest differing digit is genuine; a requested flip has exactly its named level. |
| Definition 5.1 | `request_coord`, `request_topDiff` | A helper flips the digit named by `κ` of its lower prefix. |
| Lemma 5.2(i) | `request_ne` | Every helper request differs from its current position. |
| Lemma 5.2(ii) | `phi_diag` | `phi a a = a`. |
| Lemma 5.2(iii) | `phi_serves` | A distinct comparison label serves some helper request. |
| Lemma 5.2(iv), plan (D) | `phi_digit_local` | The exact two-run locality equality. |
| General movement stability | `phi_update_stable`, `phi_topDiff_stable` | A single-helper change fixes all higher output helpers and all output digits at or above its highest changed digit. |
| Equation (5.1) | `phi_request_update_stable` | The requested-update specialization at the exact digit named by `κ`. |
| Strict output level | `phi_update_topDiff_lt` | If the output helper changes, its highest changed digit is strictly finer. |

### Review of the central mechanism

The top-coordinate identity is proved as `comparisonBits_digit`:

```text
comparisonBits x b t =
  if (∀ u, t < u → x u = b u) then b t else false.
```

Consequently, the output digit ignores the online digit at `t` and every finer
digit. In `phi_digit_local`, the top-helper case follows directly from this
identity. For a lower helper, equality of the higher online coordinates gives
equal top strings and hence the **same effective comparison label** in both
recursive calls. The induction hypothesis then applies to the same label.

The movement corollary is proved for arbitrary single-helper changes before
specializing to requests. Its boundary is deliberately `s ≤ t`, so the output
digit at the online highest changed digit `s` is preserved as well. The strict
highest-output-difference theorem separately assumes that the output strings
differ; equal outputs do not require an invented difference level. This also
covers a move at digit zero, for which the entire output helper is fixed.

Dimension zero has a unique label. Request avoidance is vacuous there, and the
service theorem only asks for a serving helper when the two labels differ.
The proofs use the globally fixed `κ` through its equivalence laws, without
enumerating tower-sized types. No injectivity or surjectivity of `phi` is
required. This completes the combinatorial review used by the quantitative
construction below.

## Outer set-chasing adversary (Milestone 3)

The outer construction uses natural-number coordinates with distance `Nat.dist`.
They form a subset of the integer line. Index `n` means manuscript set size
`m = n + 1`; the one-based public wrapper accepts `m ≥ 1` explicitly.

[`OuterGeometry.lean`](TowerLowerBound/OuterGeometry.lean) defines
`outerGeometry n`, containing the finite support `Y`, diameter `D`, additive
constant `B`, and comparison count `h`. The base is
`Y = {0,1}`, `D = 1`, `B = 0`, `h = 1`. `outerGap g` and `doubleGeometry g`
implement the exact recurrences:

```text
L = D + B + 2*h*D
Y' = Y ∪ (L + Y)
D' = L + D
B' = h*L + B
h' = 2*h
```

`outer_copies_disjoint`, `outer_support_card`, and `outer_comparison_count`
prove disjointness and the cardinalities `|Y_m| = 2^m`, `h_m = 2^(m-1)`.
The support is contained in `[0,D]` and contains `0`, `D`, and `1`.
`outer_diameter_spec` and `outer_min_spacing_spec` prove the diameter and
minimum spacing, including attainment. `outer_switch_pays` proves that a side
switch costs at least `B + 2*h*D`.

[`SetChasingRule.lean`](TowerLowerBound/SetChasingRule.lean) supplies the actual
`outerRule n`. At set size one its state records the occupied endpoint. At a
larger size its state is an active-side Boolean and a lower-level state.
`liftRequest` translates the recursive pending request into the active copy and
adds the inactive anchor. `doubleStep_internal` advances the recursive state;
`doubleStep_switch` switches sides and resets that state to its initial value.
Every request has exactly `m` points, lies in the fixed support, and excludes the
current position; a legal reply becomes the new position.

`SetChasingRule.respond` accepts a reply with a proof of membership in the
pending request. Ordinary response lists are covered by `SetChasingRule.Valid`.
The endpoint quantifies over **every** valid finite history of this implemented
rule. `requests_take` proves prefix consistency, and `requests_snoc` shows the
next request is fixed before its reply is seen. `initial_cost_eq_lineCost`
identifies the rule's cost with the actual distance travelled from zero;
`length_le_cost` proves that every completed request costs at least one unit.

[`SetChasingTraces.lean`](TowerLowerBound/SetChasingTraces.lean) defines
`SetTrace Y start requests`: an explicit start and one designated serving point
per request. `List.Forall₂` enforces both service and support membership.
The start must also lie in `Y`, and `lineCost` charges movement from it. Thus
`SetTrace Y 0 ...` has exactly the zero-start semantics of the manuscript.

[`SetChasingEpisodes.lean`](TowerLowerBound/SetChasingEpisodes.lean) proves
translation and completed-episode lifting. The essential serving-splice lemma is
`serving_splice_through_anchor`:

```text
lineCost start (xs ++ ys) ≤
  lineCost start xs + dist (lineEnd start xs) anchor + lineCost anchor ys.
```

The serving vertices are exactly `xs ++ ys`. The anchor appears only in the
cost bound. In particular, on a switching request the active comparisons serve
at a point of the pending lower request; their return to the anchor is an
accounting waypoint, never a replacement serving point. The lemma allows either
piece to be empty and discards any charged terminal return.

[`SetChasing.lean`](TowerLowerBound/SetChasing.lean) proves the episode induction
in `double_episode_bound`. Its accumulator is the valid lower-level response
history of the current episode:

1. With no remaining responses, lift the lower comparisons for the current
   unfinished episode and leave the other group stationary.
2. An internal reply extends the accumulator. Its movement is exactly the
   translated lower-level movement.
3. A switch closes the episode. `completed_episode_splice` bounds extension to
   a pending serving point and return through the anchor by `2*D` per comparison.
   The lower episode's `B + 2*h*D` overhead is absorbed by the online switch.
   The suffix starts a fresh episode on the other side.

Strong induction on the number of remaining responses permits the accumulator
to grow without assuming that an episode ever finishes. Empty accumulators and
immediate switches are included. Each lower certificate covers arbitrary
prefixes, so a higher-level interruption may stop a recursive episode anywhere.
The final unfinished episode contributes only one lower additive constant.
`double_rule_certificate` charges the right group's initial relocation from zero
once, adding `h*L` and giving exactly the stated recurrence for `B`.

`outer_rule_certificate` discharges this contract recursively for the actual
`outerRule`; the public theorem assumes no construction contract.
`set_chasing_prefix_bound` returns `2^n` supported, feasible comparisons starting
at zero, with total cost at most responder cost plus `(outerGeometry n).B`.
`set_chasing_prefix_bound_for_size` uses `m ≥ 1` and exposes the exact support
and pending-request cardinalities alongside the comparison bound:

```text
|Y_m| = 2^m,    |pending request| = m,
∃ P : Fin (2^(m-1)) → SetTrace Y_m 0 requests,
  Σ i, cost (P i) ≤ responderCost + B_m.
```

These witnesses may depend on the whole finite history; comparison paths are
offline. The support, constants, state machine, and request rule are fixed
before that history is chosen.

## Quantitative lifting (Milestone 4)

[`LineEmbedding.lean`](TowerLowerBound/LineEmbedding.lean) defines
`digitEmbed L δ x = δ * Σ t, bitValue (x t) * L^t`. All digits are zero-based.
`embed_distance_bounds` proves the highest-differing-digit lower and upper
bounds from Lemma 3.2. `embed_fine_bound` first proves the sharper bound with
numerator `L^s - 1`, then derives the strict finer-digit bound with numerator
`L^s`. The module also proves injectivity, the zero and all-one formulas,
the diameter bound, and attainment by the all-zero/all-one pair.

[`Scales.lean`](TowerLowerBound/Scales.lean) proves `exists_scales` with an
integer base `Λ ≥ 3`. Its explicit construction is the plan's unscaled witness:

```text
K = (2*h/η) * ((Λ-1)/(Λ-2))
rawTotal 0 = 0
rawScale i = 1 + K * rawTotal i
rawTotal (i+1) = rawTotal i + rawScale i * digitWidth Λ (N i)
q = η / (h * rawTotal d)
δ i = q * rawScale i
```

`rawTotal_sum` identifies the recurrence with the prefix sum of unscaled
diameters. Positivity and the hierarchy inequality are proved before applying
the common rescaling. The resulting normalization is the exact equality
`h * Σ i, Δ i = η`, and `2*h ≤ η*(Λ-2)`. The construction works for every
`η > 0`; the planned specialization `η = min(ε,1)` is available for final
theorem assembly.

[`HelperGeometry.lean`](TowerLowerBound/HelperGeometry.lean) embeds labels and
defines the finite helper supports. It proves their cardinalities, support
membership, the total diameter budget, and the correction estimate
`helper_correction_bound`. A single-helper move at highest digit `s` permits
only lower-helper changes and finer-digit changes of that helper; Milestone 2's
stability theorem and the scale inequalities bound each comparison's correction
by `(η/h)` times that online move. `helper_request_correction` specializes this
to actual requests. `Scales.moveFloor` is the minimum of the finite positive set
consisting of `1` and all `δ i * (Λ-2)/(Λ-1)`, giving a uniform positive movement
bound fixed before the algorithm.

[`TracePaths.lean`](TowerLowerBound/TracePaths.lean) proves the explicit sum-cost
identity for helpers joined to an outer coordinate. `nat_dist_cast` identifies
integer-line costs with real absolute distances. `pointsTrace` converts lists of
designated serving vertices into the original finite-index `Trace` semantics,
preserving cost, service, support membership, and the initial zero configuration.

[`MicroRequests.lean`](TowerLowerBound/MicroRequests.lean) implements the request
and state transition of Lemma 6.2. `blockEquiv` fixes a bijection between labels
and each outer state's pending request, whose cardinality is `N d`. The current
bijection is derived from the outer state: helper steps retain that state and
therefore the same bijection; outer steps advance it and use the next state's
bijection. These maps and all geometry are fixed independently of the algorithm.
`micro_request_spec` proves support, online nonservice, and service by every
designated comparison. `microStep_position` proves that the state transition is
exactly a single requested-coordinate update.

[`MicroRuns.lean`](TowerLowerBound/MicroRuns.lean) defines finite runs by lists of
micro-events, each naming the requested coordinate to move. It extracts a valid
outer response history and proves the exact decomposition
`microCost = microAuxCost + outerCost`. `microCost_growth` proves cost at least
`n * moveFloor` for every length-`n` event list, including a run that never
completes its first outer block. No infinite-sequence or termination assumption
is needed.

[`MicroTracking.lean`](TowerLowerBound/MicroTracking.lean) lifts an extended outer
schedule to genuine micro-request serving vertices. Its induction carries the
distance from the current helper position to the current designated helper
configuration as a potential. Helper steps pay the within-block correction;
outer steps pay at most the total helper diameter to enter the next block.
The empty-tail case appends no terminal vertex or correction. `lift_one_schedule`
converts the resulting serving list into a feasible supported `Trace`.

[`PrefixBound.lean`](TowerLowerBound/PrefixBound.lean) proves the separate
accounting terms from the plan:

| Term | Declaration | Bound |
| --- | --- | --- |
| Outer comparisons, including pending extension | `outer_comparison_extension_bound` | `Aout + B_m + h*D_m` |
| Within-block tracking and block entries | `blockwise_tracking_bound` | `Σ outerCosts + η*Aaux + η*(J+1)` |
| Entry normalization | `block_entry_budget` | `h * helperSpan * (J+1) = η*(J+1)` |
| Completed blocks | `completed_blocks_le_outer_cost` | `J ≤ Aout` |
| Combined bound (P) | `lifted_prefix_bound` | `Σ cost ≤ (1+η)*microCost + B_m + h*D_m + η` |

The outer schedule uniformly includes one extra pending point. For an unfinished
first block it is the point used for that block. At an exact block boundary it
is unused by the lifted serving list. For an empty micro-prefix the actual list
is empty. This uniform schedule may charge unused allowances in the upper
bound; every actual trace still has exactly one vertex per served request plus
the initial zero vertex. It never includes a fictitious terminal move.

[`MicroInteraction.lean`](TowerLowerBound/MicroInteraction.lean) connects these
event runs to an arbitrary lazy full-line `OnlineAlg`. `interactionEvents`
uses ordinary recursion on the number of micro-requests. It issues the next
request from the current state, observes the algorithm's endpoint on that
history, and selects the corresponding lazy coordinate move. `interaction_position`
proves the global representation invariant, `interaction_supported` proves
request and online-position support, and `interaction_cost_eq` identifies the
physical online cost with the event-run cost. The proved snoc equations ensure
that requests are genuine consistent prefixes.

The endpoint `exists_lifted_prefix_certificates` takes only `d > 0` and `η > 0`.
It constructs the scales and instantiates the actual outer adversary at
`m = N d`, discharging every geometric, tracking, and outer-certificate hypothesis.
It fixes `M`, `C`, and `ν > 0` before introducing the algorithm and proves:

```text
∀ A : OnlineAlg (d+1), IsLazy A →
  FinitePrefixCertificate A M (2^(N d - 1)) η C ν.
```

Here `C = B_m + h*D_m + η` and `ν = moveFloor`. These are the actual finite
prefix certificates requested by Milestone 1, with feasibility, finite support,
uniform growth, and the combined comparison bound all included.

## Public theorems and growth (Milestone 5)

[`LowerBound.lean`](TowerLowerBound/LowerBound.lean) chooses `η = min ε 1` and
uses `exists_lifted_prefix_certificates` with `d = k-1`. The resulting theorem
`uniform_lazy_certificates` fixes the finite supports, scale error, additive
budget, and positive movement floor before introducing any algorithm. It
applies the construction to `lazify A`; the certificate implication transfers
the violating request list and offline trace back to `A` by prefix domination.
This proves (F) with the exact quantifier order recorded in `Target.lean`.

[`FiniteAlgorithms.lean`](TowerLowerBound/FiniteAlgorithms.lean) defines
`FiniteOnlineAlg M` on supported request histories only. Its positions belong
to the finite spaces and serve the last request. Thus the finite-space result
does not require the input algorithm to have already been defined on full lines.
`FiniteOnlineAlg.extend` gives that extension: on supported histories it follows
the given algorithm, and otherwise it moves to the last requested tuple.
`extend_pos` and `extend_cost` prove exact agreement on supported histories and
their costs. `competitive_iff_extension` transfers the comparison-trace
definition, and `competitive_iff_finiteOptCost` connects it to the attained
finite-space optimum. `followRequests` provides an explicit legal inhabitant
whenever `k > 0` and all supports contain zero.

[`TowerGrowth.lean`](TowerLowerBound/TowerGrowth.lean) proves the strengthened
induction `tower j + 1 ≤ N j` for `j ≥ 2`, starting from `N 2 = 8` and
`tower 2 = 4`. The general step and exponentiation keep the recurrences symbolic.
Subtracting one and exponentiating gives `tower_le_H : tower k ≤ H k` for
`k ≥ 3`. The excluded case is recorded by `H_two_lt_tower_two`:
`H 2 = 2 < 4 = tower 2`.

| Public declaration | Conclusion |
| --- | --- |
| `finite_support_lower_bound` | Exact statement (F), for `k ≥ 2`, `ε > 0`, every full-line algorithm, and every additive constant. |
| `finite_support_not_competitive` | Fixed supported requests defeat every full-line algorithm below `H k / (1+ε)`, even against the finite-support benchmark. |
| `finite_metric_lower_bound` | Algorithms defined only on the chosen finite line metrics fail below `H k / (1+ε)`. |
| `finite_metric_opt_lower_bound` | The finite-metric result with the usual attained `finiteOptCost` benchmark. |
| `full_line_H_lower_bound` | On `k ≥ 2` full lines, no deterministic algorithm is `c`-competitive for `0 ≤ c < H k`. |
| `full_line_H_opt_lower_bound` | The full-line `H k` result with the `optCost` benchmark. |
| `full_line_tower_lower_bound` | On `k ≥ 3` full lines, no deterministic algorithm is `c`-competitive for `0 ≤ c < tower k`. |
| `full_line_tower_opt_lower_bound` | The height-`k` result with the `optCost` benchmark. |

For the full-line result, a ratio `c < H k` determines a positive error
`ε = (H k - c) / (2*(c+1))`, satisfying `c*(1+ε) < H k`. The finite supports
may depend on this error. No endpoint asserts a lower bound at equality or a
single finite instance achieving the exact threshold for every ratio below it.
Because finite line metrics and full lines are metric spaces, these examples
also rule out a smaller deterministic guarantee valid for every metric family.

## Scope and trust

All five milestones are complete. The public theorems use the actual recursive
request and comparison maps, outer adversary, geometric scales, and causal
micro-interaction. The abstract certificate implication remains reusable, while
the exported lower bounds discharge its construction hypotheses. The upper-bound development is documented above. Randomized algorithms and the
additional Section 9 claims are outside this lower-bound library.

[`Audit.lean`](Audit.lean) checks the transitive axiom dependencies of **every**
project declaration, including private helpers, and fails on anything beyond
`propext`, `Classical.choice`, and `Quot.sound`. It also prints the axioms of the
main milestone results and every public endpoint. The audit also derives a
literal version of (F), spelling out initial zero positions, supported requests
and positions, service after each request, and both sums of coordinate movement
costs. It independently restates both full-line results for arbitrary functions
of finite histories, assuming only zero start and legal service, and extracts a
violating trace for every additive constant. Explicit inhabitants check that the
finite and lazy algorithm quantifiers are nonvacuous.

The audit additionally checks that the main tower theorem's dependency closure
contains 18 named construction ingredients, including the actual scales, outer
adversary, locality proof, tracking, cost growth, lazification, and tower-growth
proof. Thus these ingredients occur in the main proof, rather than only in
unrelated imported declarations. Together with the expanded statements, this
checks the intended semantics, quantifiers, and discharge of the construction
contracts. No `sorry`, custom mathematical axiom, or native evaluation is used
in the proof path. The remaining logical assumptions are exactly Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

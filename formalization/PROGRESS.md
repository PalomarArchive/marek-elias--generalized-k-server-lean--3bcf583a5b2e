# Upper-bound formalization progress

## Verbatim statement appendix (3 November 2026)

Added Appendix A, on page 6 of `docs/results.pdf`, containing the three complete
theorem declarations copied verbatim from `Challenge.lean`, with namespaces,
the upper declarations' implicit context, and an explanation of the deliberate
Challenge placeholders. The prose upper bounds are the unit-weight instances
of the more general printed Lean statements.

The PDF builder now rejects declarations that differ from Challenge. Unicode
code is typeset verbatim with Adwaita Mono using Tectonic/XeLaTeX/LuaLaTeX.
All three declarations extracted from the compiled PDF match the originals
after removing layout whitespace. The appendix was visually checked; it has
no missing glyphs, overfull boxes or unresolved references. No Lean source or
theorem changed. Current PDF SHA-256:
`6749a2a8aa4f57e0dbbdbe0c6fd70a9bc96a5f0523ba81ede6a96a05be2473ac`.
The preceding full-audit record below identifies the earlier five-page snapshot.

## Full audit against the public statement note (3 November 2026)

Subject: `docs/results.pdf`, the five-page, statement-only note. PDF SHA-256:
`1e3d5f0b7f5f6262aa0d1354d33622ce918556a099bb94f034a8be9e74574f5a`.
The accompanying `docs/results.tex` has SHA-256
`eb332061217a884f016b5e187baba8fba4a7557744419bb58eb4f6ea5005f682`.

Result: no mathematical statement/proof mismatch was found. The proof libraries
and the three advertised theorem statements required no correction. This review
combines manual checking of semantics and proof interfaces with fresh source
compilation, transitive axiom/dependency audits and independent kernel replay.
It is not independent human peer review or a claim of absolute infallibility.

### Statement-to-proof correspondence

| Public statement | Checked correspondence |
| --- | --- |
| Product-space model | A state contains exactly one original position for each `Fin k` coordinate. Tuple service is exactly an existential coordinate equality. `d1` and all endpoint costs are explicit sums, not Lean's default product metric. |
| Offline optimum | Every original serving path from the prescribed start is an admissible comparator, including nonlazy paths. `Trace.ofVertices`, `Trace.vertices` and their cost identities identify list traces with the note's arrays of consecutive vertices. `FiniteRestriction.optimum_attained` and `Restricted.optimum_eq` justify an attained, unrestricted optimum even for arbitrary coordinate metrics. No terminal return is required. |
| Theorem 1 | `full_line_literal` derives `∀ A, ∀ 0 ≤ c < tower k, ∀ β, ∃ σ, c*OPT(σ)+β < ALG(σ)`. The same fixed full-line instance is used throughout. `competitive_iff_nonnegative_constant` proves that allowing all real additive constants gives the usual nonnegative-constant convention. |
| Finite-support strengthening | `finite_metric_literal` places the finite spaces before the policy, ratio and arbitrary additive constant. `finite_support_lower_bound` also defeats full-line policies that leave those spaces. Thus the additive constant may depend on the entire instance; it is not required to be uniform over metrics. |
| Lower numerical definitions | `PaperNumbers.N_eq` and `lowerH_eq` identify independently transcribed recurrences with the library. The tower starts at one. `tower_le_H` has exactly the required `k ≥ 3` condition; no claim for the excluded `k = 2` tower comparison is made. |
| Theorem 2 | `original_upper_paper_factor` gives the literal lazy history policy against arbitrary original-server vertex arrays, with the exact factor independently transcribed from the note. `PaperNumbers.bounds_eq` proves that the note's forward-order recurrence is the reverse of `Constants.bounds`; `H_eq`, `F_eq` and `factor_eq` identify all subsequent products and factors. The base entry is exactly `k`. |
| Theorem 3 | `refined_upper_literal` gives one lazy policy before all words and comparison paths, with coefficient `tower(k+4)` and no finiteness hypothesis. `RefinedFactor` proves the integer bound on the exact constructed refined factor; it does not assume the old upper endpoint or an external classical-server theorem. |
| Initial configurations | Both upper policies start at the given configuration. `comparison_with_other_start` proves that comparing against another fixed offline start adds only `C * d1 s t`, independent of the word. |
| MSS/MTS interpretation | `service_is_mss` identifies the tuple's feasible configurations with its coordinate cross. The state metric, service and benchmark agree with the hard-feasibility MSS/MTS interpretation. The allowed request family is restricted; the general MSS/MTS state-count bounds are not dimension-only bounds on this family. |

### Proof-chain review

The lower construction chooses its supports, scale separation, comparison
allowance and positive movement floor before the algorithm. Its actual causal
interaction supplies every finite micro-request prefix, even when an outer
block never finishes. The prefix certificate bounds the total cost of supported
offline comparisons; averaging gives an ordinary feasible comparison. The
positive movement floor permits arbitrarily large finite online cost and defeats
every additive constant. Lazification transfers the result to arbitrary original
policies without imposing a laziness hypothesis on the public lower theorem.

For the upper construction, the selection, posterior tracking and moving-code
interfaces retain the original named coordinates. The finite prior-based policy
observes only request prefixes. Minimax chooses one law before the word; the
second conversion gives a deterministic policy rather than an expected-cost
endpoint. The baseline finite result includes charged restarts and return costs.
The refined finite result removes the horizon by finite-action compactness.
Finite restriction preserves the original offline optimum, and compactness
chooses one assignment on all shared histories for arbitrary spaces. No
construction certificate or finite/compact/countable-space assumption survives
at the public endpoints. Zero optimum, zero-probability histories and prescribed
starts remain covered by the existing audits.

The computational limitation is unchanged and explicitly stated in the note:
the result is existence of a deterministic causal strategy. In particular,
compactness does not by itself certify computability on encoded finite inputs.
No extracted program, running-time bound or stronger effective-implementation
claim is inferred by this audit.

### Fresh verification and repository cleanup

- Added `scripts/fresh-proof-check.py`. It checks all nine dependency checkouts
  against the manifest, excludes the project's normal compiled-output directory
  from `LEAN_PATH`, and recompiles all **193** non-Challenge Lean source modules
  into a fresh temporary tree. These comprise 179 nested proof modules, the
  library/solution/audit-support roots, and all ten audits. It records every
  source SHA-256 and rejects source changes during the run.
- The fresh run passed. Its per-module logs and source manifest are at
  `/tmp/kserver-fresh-audit-_a8_1x83/audit-manifest.json`; the driver log is
  `/tmp/kserver-fresh-proof-check.log`. All ten audits passed against those fresh
  artifacts. The expanded conventional audit covers **44** declarations.
- `bash formalization/verify-palomar.sh` passed again: the normal build and all
  ten audits, all three Comparator statement matches, and con-ron, NanoDa and
  Lean's default kernel. Con-ron accepted **44,388** exported declarations.
  The run log is `/tmp/kserver-results-full-verify.log`.
- Namespace audits cover 962 lower, 3,410 upper and 19 combined-semantic
  declarations, with only `propext`, `Classical.choice` and `Quot.sound`.
  The only statement admissions remain the three deliberate Challenge holes;
  Challenge is excluded from the proof build and checked separately by Comparator.
  Existing deprecation/style warnings remain non-fatal.
- Local source/configuration preflight passed for 194 Lean files. Updated
  metadata passes the published `formalization.yaml` JSON schema.
- Removed the five private manuscript and planning PDFs. `docs/results.pdf` is
  now the only PDF in the repository. README links and metadata identify it as
  the public statement source; historical manuscript provenance is retained
  without claiming that the private files are bundled.

## Conventional competitive-analysis audit (3 November 2026)

Added `ConventionAudit.lean` to the routine check script. Its 17 declarations
check the nonnegative-additive-constant convention, the full-line lower bound
in OPT form, and finite spaces chosen before the policy, ratio and arbitrary
additive constant. Both upper bounds are derived against literal arrays of
original-server positions with only the prescribed start and tuple-service
conditions. The audit also identifies the MSS feasible sets and proves that
using another fixed offline start adds only `C * d1 s t` to the guarantee.
Only `propext`, `Classical.choice` and `Quot.sound` occur in its dependencies.

Compared these conventions with Borodin--Linial--Saks (JACM 1992), Sitters
(SICOMP 2014, Section 1.3), and the generalized/weighted-server references.
No quantifier, additive-constant, causality or comparator mismatch was found.
The manuscript note now states the allowed dependencies of the additive
constant and the exact MSS/MTS interpretation explicitly.

Computational scope remains a substantive distinction: the upper endpoints
prove existence of causal deterministic strategies. In particular, the refined
finite-space horizon-removal proof uses finite-action compactness. No theorem
of computability on encoded rational inputs or executable extraction is proved.
The paper and README now say this explicitly; no effective algorithm is
inferred solely from compactness. The mathematical endpoint statements and
their proofs are unchanged.

Validation: the full build (9,117 jobs), all ten audits and local source
preflight (194 Lean files) passed. Comparator matched all three advertised
statements; con-ron accepted 44,388 declarations, and NanoDa and Lean's default
kernel accepted the solution. The final 17-declaration conventional audit was
also recompiled separately after adding the alternative-start comparison.
The five-page LaTeX note compiled without layout or reference warnings.

## Post-checkpoint-6 correctness review

Reviewed the deterministic scope against `tower_exposition.pdf`,
`generalized_k_server_finite.pdf` and `tower_height_refinement.pdf`.
No correctness defect or unresolved construction assumption was found in the
reviewed endpoints. No proof changes were needed.

The semantic review checked the original named coordinates, sum movement metric,
service after each request, prescribed common start, all feasible offline traces,
prefix-only online decisions and policy quantifiers preceding all words/horizons.
The lower-bound supports precede the algorithm, ratio and additive constant.
The combined audit proves exact online/offline cost agreement between the two
libraries, rather than relying on matching terminology.

For the refinement, the review followed the coordinate-core identities, exact
support recurrence, profile/witness bound, selector initialization pins, retained
and encoded partial-standard requests, both physical conversion passes, minimax,
deterministic replay, horizon removal, arbitrary-space restriction and positive
metric scaling. Infinite alphabets are used for the flat semantics internally;
no infinitude or compactness assumption leaks into the final metric-space theorem.
The finite restriction preserves the original offline optimum by offline
lazification, and one restriction handles each entire finite family of histories.
The numerical proof uses the exact recurrence and factor, with `tower 0 = 1`,
and proves the claimed `tower(k+4)` bound for `k ≥ 2`.

Audit coverage was checked separately: all 179 library modules under
`TowerLowerBound/` and `UpperBound/` are imported with private bodies by
`AuditSupport.lean`. The source scan found no `unsafe`, `implemented_by`,
`extern`, `admit` or `native_decide` declarations. The only deliberate statement
holes remain the three independent Challenge claims, outside the proof library.
Randomized results, the optional classical-input improvement and executable
extraction remain outside the claimed scope.

Review validation: `bash formalization/verify-palomar.sh` passed the full
9,117-job build and all nine audits. The namespace scans again covered 962 lower,
3,410 upper and 19 combined declarations; only `propext`, `Classical.choice`
and `Quot.sound` were found. Comparator matched all three independent claims;
Con-ron (44,388 declarations), NanoDa and Lean's default kernel accepted the
exported solution, ending with `Your solution is okay!`. Source/configuration
preflight passed for 193 Lean files, metadata passed the v0.4 schema, and
`git diff --check` passed. This review changed only these progress notes.

## Deterministic tower-height refinement — checkpoint 6 complete

Source: `tower_height_refinement.pdf`, deterministic Theorem 1.1, including
arbitrary metric spaces, positive weights and weighted-k-server specialization.

- `StandardRestriction.lean` proves `liftRequest_standard_iff` and
  `liftWord_standard_iff`. The finite-space restriction preserves the literal
  one-point-per-coordinate invariant exactly, in both directions.
- `RefinedCompactness.lean` defines the finite-space input with explicit
  partial-standard trace semantics, proves it suffices on every finite family
  of words, and applies finite-action compactness. One restriction contains the
  start and every offered point of that entire family, including shared prefixes.
  `Restricted.optimum_eq` preserves the original comparator exactly; its proof
  lazifies unrestricted offline traces before restricting them. The resulting
  causal policy is lazy and independent of the eventual word or horizon.
- `refined_arbitrary` and `refined_tower_arbitrary` discharge this finite-space
  input using the actual checkpoint 4 construction and checkpoint 5 numerical
  bound. Their only instance hypotheses are the original coordinate metrics.
  There is no space compactness, boundedness, countability or finiteness premise,
  and no assumed geometric, probabilistic or online-conversion certificate.
- `RefinedWeighted.lean` applies genuine positive metric scaling and verifies
  agreement with the explicit weighted online and offline costs. It exports
  `refined_standard_weighted` with the exact `fnew` factor for positive `k`, and
  the main `refined_tower_standard_weighted` theorem with factor `tower(k+4)`
  for `k ≥ 2`. Both quantify over all tuple histories and all legal original-server
  comparison traces from the same prescribed start, with no additive term.
  The more general partial-standard versions are exported as well.
- `refined_tower_weighted_servers` specializes to diagonal point requests in one
  arbitrary metric space, with arbitrary positive weights for the original
  named servers. Its service, laziness and weighted-cost claims are explicit.
- `CombinedAudit.lean` now also interprets the refined upper policy in the
  real-line lower-bound model, proves exact cost agreement, and derives
  `H(k) ≤ tower(k+4)` from the actual impossibility/existence statements.
- `RefinedFinalAudit.lean` checks the literal arbitrary-space weighted statement,
  finite-restriction invariance, metric-scaling identity and an unbounded real-line
  instance. Its 32 required dependencies connect the final theorem to coordinate
  cores, the support recurrence, finiteness, selector, both physical passes,
  minimax, numerical tower estimate, finite restriction and compactness.
  It rejects dependence on the old finiteness/competitive endpoints.
- The independent mathlib-only `Challenge.lean` now includes the new weighted
  tower theorem as a third statement. `comparator.json` and `formalization.yaml`
  include that claim and the refinement manuscript. The three intentional
  Challenge statement holes are separate from the admission-free proof library.

Validation: the full build passed (9,117 Lake jobs), as did all nine audits.
The namespace scans covered 962 lower-bound, 3,410 upper-bound and 19 combined
semantic declarations. The final audit found all 32 required ingredients; only
`propext`, `Classical.choice` and `Quot.sound` occur in the proof dependencies.
The local preflight passed for 193 Lean files, metadata passed the v0.4 JSON
schema, and `git diff --check` passed.

Sandboxed Palomar Comparator matched all three independent statements.
Con-ron, NanoDa and Lean’s default kernel each accepted the exported solution;
the final result was `Your solution is okay!`. The theorem signature uses an
explicit natural-number positivity proof to avoid a generated-helper mismatch
between Challenge and Solution.

This completes the six checkpoints for the deterministic improved upper bound.
Randomized results and rational executable extraction are not claimed.

## Deterministic tower-height refinement — checkpoint 5 complete

Source: `tower_height_refinement.pdf`, Lemma 4.1, equation (9), and the deterministic
factor estimate in the proof of Theorem 1.1.

- `SupportGrowth.lean` proves monotonicity and the recurrence lower bound
  `2^(r*b(r-1)) ≤ b r`. The latter gives `2^(r^2) ≤ b(r-1)` for `r ≥ 4`.
  Consecutive binomial products give `P r ≤ r^r*b(r-1)*P(r-1)`.
  The integer inequalities `(r^r)^2 ≤ b(r-1)` and `16*P(r-1)^2 ≤ b(r-1)`
  imply `4*P r ≤ b(r-1)^2`. Together with the bound for `r+(C r)^2`, this
  proves the paper's `b r ≤ 2^(b(r-1)^2)` for every `r ≥ 3`; the `r=3` case
  uses the previously verified exact value.
- `RefinedTower.lean` reuses the lower-bound library's `tower` definition, with
  `tower 0 = 1` and `tower 4 = 65536`. It establishes all three bounds in (9)
  in integer form for `k ≥ 2`: `(b k)^3 ≤ tower(k+2)`,
  `(H k)^3 ≤ tower(k+2)^2`, and `(F k)^2 ≤ tower(k+3)`.
  The first is an induction from `20^3 ≤ 65536`. The product identity
  `H k = P k*(b k+1)` gives `H k ≤ (b k)^2`. For the final estimate a certified
  binary length `L = Nat.log 2 (b k)+1` satisfies `b k ≤ 2^L` and `4L ≤ b k`.
  Thus `F k^2 ≤ 2^(4*L*H k) ≤ 2^((b k)^3) ≤ tower(k+3)`.
  This avoids fractional real powers and the paper's real-logarithm estimates.
- `RefinedFactor.lean` obtains `H k ≥ 21*(k+1)` from the first two profile
  factors and consequently `F k ≥ 100*k`. It bounds each factor in the exact
  expression (12) by an integer power of two, proving
  `fnew k ≤ 2^(100*F k*k) ≤ 2^((F k)^2) ≤ tower(k+4)`.
- `RefinedTowerFinite.lean` applies the numerical bound to the already
  constructed checkpoint 4 policy. Both partial-standard and literal tuple
  endpoints retain prescribed start, legal lazy service on the original
  coordinates, strict comparison with every offline trace, and one policy
  independent of horizon. Only finite metric spaces are claimed here.
- `RefinedTowerAudit.lean` expands the exact factor, checks all numerical
  statements and tower normalization, and verifies 18 dependencies linking
  the finite-policy endpoint to both the numerical proof and the refined
  finiteness/online construction. It is included in `check.sh`.

Validation: `bash formalization/check.sh` passed the full build (9,114 Lake
jobs) and all eight audits. The upper namespace scan covered 3,394 declarations;
the new endpoint contains all 18 required ingredients. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. The four new library modules compile
without warnings or admissions. The local Palomar preflight passed for 189 Lean
files, and `git diff --check` passed. Independent Comparator kernels were not
rerun at this checkpoint.

Arbitrary-space and positive-weight exports remain checkpoint 6. Existing
Palomar Challenge statements remain unchanged.

## Deterministic tower-height refinement — checkpoint 4 complete

Source: `tower_height_refinement.pdf`, Section 5 and equations (11)–(12).

- Generalized `CategoryBound`, category edge coupling and local selection to a
  supplied witness count `F`. The original category-budget interface defaults to
  `Constants.F k D`, preserving the original parameter choices. `SelectorMap`
  separates Lipschitz/Dirac geometry from request service; the existing
  reference, auxiliary and physical movement theorems now use this shared
  geometry. Original public algorithmic endpoints still compile.
- `RefinedSelector.lean` constructs a fixed selector using the new finiteness
  theorem, quantifying only over justified partial-standard crosses. The proof
  includes single-coordinate Dirac initialization pins. No selector certificate
  is assumed at the exported endpoint.
- `StandardHistory.lean` proves the request invariant through prefixes,
  concatenation, padding, retained literals and coordinate images. Coding keeps
  the original `Fin k` index: internal radial code components do not add servers.
- `RefinedParameters.lean` verifies all parameters of (11)–(12), the balanced
  category bound, tracker exponent and pool size, and the strict selector budget.
  In particular `q = 6*F*k+1`, `M = 4^q`, and `m = 2*F*q*(1+2*F)^k` for positive
  `k`. The exact `fnew` expression is related algebraically to the two physical
  conversion factors by `6*C_H = fnew`.
- `RefinedTransfer.lean` applies the original movement proofs to that same new
  selector in both conversion passes. Its policy is legally completed outside
  partial-standard histories; the new cost guarantee applies only inside the
  intended request class. Prefix equality and causality connect actual online
  costs to the law-sequence bounds.
- `RefinedClosure.lean` restricts minimax columns to partial-standard words,
  constructs canonical original-server comparison traces, removes the prior,
  and replays the resulting finite law deterministically. Last-request padding
  preserves the class and the offline optimum. The already-proved finite-action
  compactness theorem produces one horizon-independent lazy policy. This uses
  the bound `C_H` without the original restart loss; weakening to `6*C_H` gives
  exactly the manuscript's advertised factor. No randomized competitive result
  is exported.
- `RefinedFinite.lean` exports `refined_finite` for all partial-standard histories
  and `refined_finite_standard` in literal tuple-history semantics. Targets are
  arbitrary finite metric spaces, the initial configuration is prescribed,
  service is lazy and uses the original named coordinates, and comparison is
  strict against every legal trace from the same start.
- `RefinedOnlineAudit.lean` independently expands the request condition, cost,
  tuple-policy statement and numerical formula; it checks 25 construction
  dependencies and rejects dependence on the original finiteness/competitive
  endpoints. `check.sh` now includes all seven audits.

Validation: the full build passed (9,110 Lake jobs), and the existing six audits
passed. After fixing a syntax error in the new audit's dependency-check command,
its separate rerun passed as well: all seven audits now pass. The upper namespace
scan covered 3,311 declarations; the new endpoint contains all 25 required
construction ingredients and no original-bound endpoint dependency. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. All six new library modules
compiled without warnings. Local Palomar preflight passed for 184 Lean files;
`git diff --check` passed. Independent Comparator kernels were not rerun.

The numerical tower estimate is checkpoint 5. Arbitrary-space and positive-weight
exports are checkpoint 6. Existing Palomar Challenge statements remain unchanged.

## Deterministic tower-height refinement — checkpoint 3 complete

Source: `tower_height_refinement.pdf`, equation (8) and Corollary 3.2.

- `SupportProfiles.lean` defines the dimension-ordered profile
  `choose k (k-d) * b (k-d)`, proves its boundedness from checkpoint 2, and
  defines `H k` and `F k`. `H_eq_prod` verifies the literal support-indexed
  product in equation (8). Image monotonicity and strict decrease under proper
  inclusion are proved for the new profile. Boundary values include `H 0 = 1`,
  `F 0 = 1`, `H 1 = 2`, `F 1 = 4`, and `H 2 = 63`.
- `RelationWitness.lean` now factors its existing hierarchy induction through
  `RelationRank`. The original arbitrary-cross theorem retains its statement
  and instantiates the interface with its original component bounds.
  `StandardRelationWitness.lean` supplies a second concrete instance with the
  proved support-wise bounds. Both proofs use the same binary hierarchy,
  satellite alphabets, exact projection/intersection semantics and pruning.
  The retained-label budget is `2^(H-1-rank)`, which is proved at most `H^H`.
- `RefinedFiniteness.ultrametric_selection_finiteness` proves the requested
  infeasible-subfamily theorem for partial-standard crosses, including pins
  and empty requests. Labels can share locations or have pseudodistance zero.
  No finiteness restriction on target spaces is needed, and a feasible selection
  is always defined on the entire source. A base configuration supplies target
  nonemptiness. The nearest-anchor extension transfers the finite labelled
  source result to arbitrary pseudoultrametric sources.
- `RefinedFiniteness.ultrametric_selection_of_small_subfamilies` exports the
  equivalent local-to-global result for subsequent online integration.
- `RefinedFinitenessAudit.lean` expands the request restriction, product bound
  and selection semantics independently, and checks 15 required dependencies
  connecting the endpoint to the support induction, core identities, hierarchy
  and nearest-anchor construction. It is included in `check.sh` and the new
  modules are included in the exhaustive upper-namespace axiom audit.

Validation: the full Lake build passed (9,104 jobs), followed by the lower,
upper, combined-model, core and support audits. After correcting the explicit
semantic expansion in the new audit, its separate rerun also passed: all six
audits now pass. The upper namespace scan covered 3,174 declarations; the new
endpoint includes all 15 required construction ingredients and uses only
`propext`, `Classical.choice`, and `Quot.sound`. The local Palomar preflight
passed for 177 Lean files, and `git diff --check` passed. Independent Palomar
Comparator kernels were not rerun for this checkpoint.

The refined online competitive theorem and numerical tower-height estimates
remain for subsequent checkpoints. The two existing Palomar Challenge statements
are unchanged; no new Comparator claim is introduced at this checkpoint.

## Deterministic tower-height refinement — checkpoint 2 complete

Source: `tower_height_refinement.pdf`, Section 3, equations (5)–(6) and Theorem 3.1.

- `StandardRelations.lean` defines `PartialStandard` (injectivity of the coordinate
  projection on the offered literals) and the concrete `StandardGenerated`
  expression class. Empty requests, single-coordinate pins and full tuple crosses
  belong to it. Subsets and coordinate images preserve the request invariant;
  cores preserve the expression class. Every such expression inherits the
  original antichain and properness invariants.
- `SupportRecurrence.lean` defines the well-founded sequence `b`, the positive
  dimension profile `tail`, and constants `C` and `P`. Theorems `C_eq_sum`,
  `P_eq_prod` and `recurrence_explicit` verify the exact formulas indexed by
  support sizes `1,…,r-1`. The auxiliary convention is `b 0 = 0`; the paper's
  base and recurrence values are proved: `b 1 = 1`, `b 2 = 20`, and
  `b 3 = 3972 * 2^243 - 3969 < 2^255`. No native evaluation axiom is used.
- `SupportBounds.lean` proves `StandardGenerated.exact_support_count_le` and
  `dimension_count_le`. A strong induction on support size surrounds the actual
  expression induction. It applies the existing `RankDerivation.bound` at ambient
  dimension `k-|I|` to the core cylinder. Smaller supports bound the higher layers
  by partitioning them over `I.powersetCard s`. Thus enumeration of the smaller
  coordinate product is unnecessary in this proof, while the numerical recurrence
  and the result agree exactly with the manuscript. The ambient dimension and
  alphabets are universally quantified; no ambient parameter enters `b`.
- `SupportAudit.lean` checks literal recurrence and endpoint statements, numerical
  values, genuine tuple/pin/empty leaves, and rejection of two offered points in
  one coordinate. Its dependency check requires 14 proved ingredients, including
  the core identities, support partition, restricted leaf count, profile ranks,
  intersection inequalities and the strengthened rank/count induction.

Validation: `bash formalization/check.sh` passed the full build and all five
audits. The upper namespace scan covered 3,116 declarations; all previous lower,
upper, combined-model and core audits passed. Only the standard three axioms
occur. The three new library modules compiled without warnings or admissions.
The improved geometric finiteness theorem and the online competitive theorem
are not yet claimed. The existing Palomar Challenge is unchanged.

## Deterministic tower-height refinement — checkpoint 1 complete

Source: `tower_height_refinement.pdf`, Lemma 2.1 (3 November 2026).
Only the deterministic refinement is in scope.

- `UpperBound/CoordinateCore.lean` defines fixed supports and represents a core
  as a cylinder in the ambient product. `core_carrier` proves exactly the
  universal outside-fiber characterization over infinite alphabets.
- `core_canonical`, `core_inter`, and `core_image` prove the algebraic identities.
  `core_image_carrier` and `core_fiber_image` provide the actual surjective-image
  semantics, with the required hypotheses explicit.
- `core_cross` proves the leaf rule: discard the literals outside the retained
  coordinate set. Empty relations, full coordinate sets, repeated cores and
  nested cores are covered as well.
- `UpperBound/CoreRestriction.lean` constructs the actual product on `Fin I.card`.
  `restrictCoreFlat_le_iff` and `restrictCoreFlat_injective` establish order
  reflection and injectivity on supported cylinders. `restrictedCore_antichain`
  preserves canonical components; `restrictedCore_point_count` proves exact
  equality between the number of components with support `I` and the number of
  zero-dimensional components in the restricted core. `restrictedCore_carrier`
  connects membership to the ambient cylinder representation.
- `CoreAudit.lean` checks literal endpoint statements, empty/full boundary cases,
  nine required dependencies, and the allowed axioms. `AuditSupport.lean` imports
  both new modules' private bodies for the full namespace traversal.

Validation: `bash formalization/check.sh` passed the complete build and all four
audits. The upper-namespace scan covered 3,029 declarations; the lower and combined
audits also passed. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
Both new library modules compile without warnings or admissions.

The improved recurrence and competitive bound remain future checkpoints. The
existing Palomar Challenge still advertises only the previously completed bounds.

Historical source: `generalized_k_server_finite.pdf`, a private 43-page draft
dated 1 November 2026, and `generalized_k_server_upper_bound_lean_plan.pdf`.
These manuscript and planning PDFs are not distributed.

## Scope and status

**Checkpoints 1–8 are implemented for the agreed mathematical-existence scope.**
`baseline_finite` proves the reviewed baseline target; `self_contained_finite`
proves the improved finite-metric bound. `baseline_arbitrary` and
`self_contained_arbitrary` extend them to arbitrary metric spaces.
`fsc_standard_weighted` states the standard-request result with arbitrary positive
weights, one original server per coordinate, the prescribed common start,
lazy service, no horizon input, and zero additive term. These endpoints are
unconditional, with no geometric, probabilistic, classical-server, or compactness
contract assumed.
Theorem 3.1 (`ultrametric_selection_finiteness`), the parameterized common-moment
selector, both causal conversion bounds, and the exponential-size posterior
tracker, moving-pool projection, fixed-target encoding and stable decoder are
proved without construction contracts.

The agreed target is mathematical existence of a deterministic causal policy,
with exact real arithmetic, unrestricted running time, and **strict**
competitiveness (zero additive constant). Rational executable extraction is
outside the current scope. The baseline and self-contained improved factors are
both proved unconditionally. The optional classical-server refinement must keep
its external theorem explicit unless that theorem is also proved.

The upper library is independent of the completed lower-bound proof. Namespace:
`GeneralizedKServer.UpperBound`. Entry point: [`UpperBound.lean`](UpperBound.lean).
Both libraries use Lean `v4.24.0` and mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; the existing manifest is unchanged.

## Checkpoint 1: completed interfaces and proofs

| Module | Main declarations | Source / obligation |
|---|---|---|
| `UpperBound/Model.lean` | `Config`, `Cross`, `Request`, `Serves`, `d1` | Section 2.1: dependent coordinate spaces, labelled options, nonempty requests of cardinality at most D, explicit sum cost |
| `UpperBound/Model.lean` | `OnlineAlg`, `HorizonAlg`, `BoundedHistory`, `followRequests` | Section 9: one response on every observed history; bounded histories and finite-horizon policy tables are finite on finite metrics |
| `UpperBound/Trace.lean` | `Trace`, `onlineTrace`, `onlineTrace_cost`, `Trace.cost_eq_sum` | Exactly one serving vertex per request and the prescribed initial vertex, with the ordinary consecutive-coordinate movement sum |
| `UpperBound/Trace.lean` | `optCost_attained`, `optCost_nonneg`, `optCost_sublist`, `optCost_prefix`, `optCost_padLast` | Sections 2 and 9: nonempty finite family of original-server traces; attained optimum; shortcut deletion; repeat-last padding |
| `UpperBound/Trace.lean` | `StrictCompetitive`, `strictCompetitive_iff_optCost`, `horizon_strictCompetitive_iff_optCost`, `strictCompetitive_zero_optimum` | Zero additive term, every finite word / every horizon prefix, including OPT = 0 |
| `UpperBound/Lazification.lean` | `lazyNext_potential`, `lazify_isLazy`, `lazify_cost_le`, `offline_lazification` | Sections 10 and 12.1: synchronize one offered coordinate on a miss; no motion on a hit; potential starts at zero |
| `UpperBound/Specialization.lean` | `tupleCross_card`, `serves_tupleCross`, `scaledMetric`, `scaled_traceCost`, `scaled_algCost` | Sections 1–2 and 10: tuple requests have exactly k distinct labelled options; positive weights give genuine metrics and exactly the intended costs |
| `UpperBound/Causality.lean` | `CausalRule`, `run_snoc`, `run_eq_of_prefix_eq`, `toOnlineAlg` | Section 9 / plan §2: a fixed rule sees state, current request, and supplied current law; modifying laws away from observed prefixes has no effect |
| `UpperBound/Constants.lean` | `B_recurrence`, `B_last`, `B_add`, `C_eq_sum`, `Q_eq_prod`, `H_eq_prod`, `factor_pos`, `six_C_H` | Equations (1)–(3): descending B recurrence, untruncated subtraction, literal tail sums/products, positive factors, and 6 C_H = C(k,D) |
| `UpperBound/Target.lean` | `InstanceTarget`, `FiniteMetricTarget`, `BaselineFiniteTarget`, `HorizonTarget`, `instanceTarget_iff_literal` | Theorem 2.1's reviewed quantifiers and independent raw-history/serving-vertex expansion |

## Checkpoint 2: finite probability and transport

All entries below are proved from finite sums and mathlib, without assumed
transport, conditioning, or gluing contracts. This implements plan §3, serving
the manuscript's Sections 4–9 and the joint-law discussion in Section 11.6.
The scope is finite probability spaces and finite time intervals, with arbitrary
real probabilities.

| Module | Main declarations | Verified obligation |
|---|---|---|
| `UpperBound/FiniteLaw.lean` | `FiniteLaw`, `expect`, `mass`, `map`, `bind`, `prod`, `mix` | Nonnegative normalized laws; expectation identities for pushforward, kernels, mixtures and products |
| `UpperBound/FiniteLaw.lean` | `conditionWith`, `mass_mul_conditionWith`, `fiber`, `bind_fiber`, `fiber_map` | Total conditioning with normalized zero-row fallbacks; weighted identities remove fallback contributions; disintegration |
| `UpperBound/FiniteProducts.lean` | `pi`, `expect_pi_prod`, `pi_marginal`, `expect_sum`, `mass_union_le`, `exists_of_mass_pos` | Dependent finite products, marginals, union bounds and positive-probability witnesses |
| `UpperBound/Coupling.lean` | `Coupling`, `ofMatrix`, `row_sum`, `col_sum`, `prod`, `diagonal`, `swap`, `map` | Actual joint laws and nonnegative matrices with prescribed marginals; product, diagonal and projected couplings |
| `UpperBound/Coupling.lean` | `exists_min_cost`, `transportCost_attained`, `transportCost_le`, `transportCost_map_le`, `W1_self`, `W1_symm` | A minimum on the nonempty compact marginal-constrained polytope; explicit transport costs and projection inequalities |
| `UpperBound/Gluing.lean` | `kernel_mass`, `extend_pair`, `exists_gluing`, `exists_composition`, `W1_triangle` | Conditional kernels, correlation-preserving joint extension, exact edge-joint gluing and the transport triangle inequality |
| `UpperBound/TreeGluing.lean` | `OrderedTree.exists_joint`, `exists_path_law`, `path_expected_cost`, `exists_optimal_path_law` | One finite joint law realizes every prescribed vertex marginal and edge coupling, with exact path cost |
| `UpperBound/MaximalCoupling.lean` | `maximal`, `maximal_mismatch`, `totalVariation_le_mismatch` | Diagonal common mass plus residual coupling; mismatch equals finite total variation and is minimal |
| `UpperBound/FiberCoupling.lean` | `exists_category_lift`, `liftCategories_projects`, `liftCategories_expect` | Lift to original marginals and recover the exact category joint law, including zero-mass categories |
| `UpperBound/Observations.lean` | `conditionalLaw`, `total_expectation`, `Refines`, `tower_weighted`, `tower` | Finite observation maps, refinement, conditioning and the tower identity |
| `UpperBound/Observations.lean` | `conditionalCoupling`, `expected_predictive_transport_le` | The earlier-observation conditional joint law couples the previous posterior with the next predictive law; its cost is charged to hidden movement |
| `UpperBound/JointLaw.lean` | `JointLawRule`, `applyCoordinateKernels_prob`, `applyCoordinateKernels_marginal` | The causal interface takes full joint laws; coordinate kernels produce the full mixture `∑ x, μ(x) ∏ i, Kᵢ(xᵢ,yᵢ)` |

## Checkpoint 3: flats, profiles, hierarchy and finiteness

All entries below are proved. In particular, the finiteness endpoint has no
assumed profile, hierarchy, selection, or extension contract. Its only geometric
hypotheses are the source pseudoultrametric and coordinate target ultrametrics.

| Module | Main declarations | Source / verified obligation |
|---|---|---|
| `UpperBound/Flats.lean` | `Flat`, `carrier_subset_union_iff`, `canonical_unique` | Lemma 3.2: option-valued pins, dimension, generic-point irreducibility over infinite alphabets, unique maximal-component representation |
| `UpperBound/ComponentProfiles.lean` | `exists_last_difference`, `above_eq_of_counts`, `count_le_of_above_eq` | RF1 and Lemma 3.3: the last differing dimension has fewer components; equal higher counts force equality of higher components and monotonicity at the next dimension |
| `UpperBound/FlatOperations.lean` | `inter_carrier`, `image_carrier`, `image_count_le`, `inter_count_le` | RF2–RF3: exact intersection and surjective-image semantics, preserved flat dimension, and the `n_d(S)+n_d(T)+C²` intersection bound |
| `UpperBound/ProfileRank.lean` | `rank_lt`, `rank_injective`, `rank_lt_of_last` | Mixed-radix encoding of descending dimension profiles, bounded by the product of successors of the component bounds |
| `UpperBound/ProfileInduction.lean` | `rankBound_step`, `RankDerivation.bound` | RF4: symbolic `2*g(r+1)+C²=g(r)` and the strengthened numerical structural induction |
| `UpperBound/Profiles.lean` | `Generated.bounded_tail`, `count_le`, `rank_lt`, `rank_strict_of_subset`, `Flat.proper_carrier_ne_univ` | Lemma 3.4: the actual generated flat operations construct the numerical derivation; descending induction proves every `B_d` and the rank bound `< H` |
| `UpperBound/CrossFlats.lean` | `cross_carrier`, `cross_generated` | Request crosses of width at most D, including the empty cross, give generated proper relations |
| `UpperBound/BallQuotients.lean` | `Alphabet`, `mk_eq`, `project_surjective`, `retract_dist_le` | Infinite closed-ball alphabets, surjective coarsening maps, and retraction to original targets |
| `UpperBound/Hierarchy.lean` | `radius`, `exists_split` | Finite binary source hierarchy with exact cross-child source distance equal to the parent radius; zero-distance labels are retained |
| `UpperBound/SelectionRelations.lean` | `Realizes`, `project_iff`, `split_iff`, `singleton_iff`, `empty` | Both directions of RF5, exact leaf constraints, and universal unconstrained relations; the domain and active request set are separate |
| `UpperBound/WitnessBudget.lean` | `witnessBudget_branch`, `witnessBudget_le_F` | A binary branch consumes profile rank; `2^(H-1-rank) ≤ H^H = F` |
| `UpperBound/RelationWitness.lean` | `exists_relation_witness` | A subset of original labels of bounded size represents exactly the same root relation; redundant intersections are removed constructively in the proof |
| `UpperBound/NearestAnchor.lean` | `nearest_nonexpansive`, `exists_extension`, `exists_extension_empty` | Lemma 3.5: extension into any metric target, including zero source pseudodistance, empty anchors, and preservation of the set of assigned values |
| `UpperBound/Finiteness.lean` | `SelectionFeasible`, `extend_label_values`, `ultrametric_selection_finiteness`, `ultrametric_selection_of_small_subfamilies` | Theorem 3.1 and its local-to-global form, with a separate finite label type and location map, literal `F(k,D)`, and coordinatewise nonexpansiveness |

The theorem takes a configuration `base` to express nonemptiness of each target.
It allows empty crosses, coincident locations, distinct locations at zero
pseudodistance, and an empty label type. The bound depends only on `k` and `D`.
In fact the proof also permits infinite targets and an infinite source with
finitely many labels, so the finite-source/finite-target manuscript theorem is
an immediate specialization. No completeness or target-rank hypothesis appears.
The maps satisfy one nonexpansiveness inequality per coordinate, not a
nonexpansiveness requirement for the sum metric.

The following proof-design changes simplify the source argument without changing
its exported constant or feasibility semantics:

* Satellites are encoded directly in the ball quotients. `Balls.Related r` uses
  the original closed-ball relation on original points and equality on the
  added natural-number symbols, with no mixed equivalences. These are exactly
  the quotients of the manuscript's satellite extension at all relevant radii
  below its separation scale. Thus no otherwise unused real separation scale
  is introduced. The quotient maps and retraction are proved explicitly.
* The finite source is split into two parts with cross-distance equal to its
  diameter. A child may have the same radius as its parent; recursive progress
  is by cardinality. Zero-radius splits preserve all original labels. This
  replaces the multiway source ball tree and formal singleton intersections.
* The small witness is proved by induction on this binary hierarchy. If an
  intersection equals one projected input, discard the other input's requests.
  Otherwise its profile rank is strictly smaller than both input ranks. This
  gives the stronger internal bound `2^(H-1-rank)` and hence the specified `F`.
  Both full and reduced families have exact selection semantics on the same
  whole domain; no request-minimality or unary-node suppression contract is
  left to prove.
* The nearest-anchor proof uses a fixed choice of minimizer determined by the
  complete vector of anchor distances. If two source points are closer than
  their nearest anchor, their anchor-distance vectors agree, so they choose
  the same anchor. This proves a nonexpansive projection directly. Composing
  with the assigned map proves Lemma 3.5 with the same Lipschitz constant and
  only previously assigned target values, even for an infinite source.

## Checkpoint 4: common moments, fixed selector and causal conversion

The acceptance endpoints are proved. `Moments.exists_selector` accepts any
proved `CategoryBound k D Γ`, not just the coarse baseline value of Γ. The
category budget uses the **sum** of retained anchor counts, so the balanced
bound in checkpoint 8 instantiates this theorem without duplicating it.
`baseline_C_U`, `baseline_C_R`, `baseline_online_C_U`, and
`baseline_online_C_R` choose their scales and selector internally; they assume
no unproved geometric or probabilistic contract.

| Modules | Main declarations | Source / verified obligation |
|---|---|---|
| `DyadicScales`, `FiniteBalls` | `exists_scales`, `fine_iff`, `sum_below_le`, `category_match_anchor` | RS1: finite common dyadic scales, singleton finest partition, coarse diameter bound, finite geometric sum; zero-diameter spaces included |
| `CategoryMoments`, `RetainedCategories` | `indicator_expansion`, `coefficient_nonempty_sum`, `totalVariation_le`, `variation_le` | Lemma 4.1: wildcard expansion, cancellation of the constant term, exact `η(∏(1+2qᵢ)−1)` total-variation estimate for full joint laws |
| `ProductCouplings`, `PartialMoments`, `Moments` | `indicator_movement`, `feature_movement`, `moment_transport`, `energy_transport`, `energy_le_max`, `energy_dirac` | UC4–UC5: actual ball indicators, weighted variation at most `2^(k+1)d₁`, transport and energy bounds, common Dirac maximum `(2^k−1)∑2^j` |
| `WeightedProfiles`, `ProfileGeometry` | `metric`, `triangle_max`, `distance_is_scale`, `moment_close_at_scale`, `radius_cut` | RS2: maximum weight of a changed grid entry is an ultrametric; exact successor scale, finest partition at zero, and constant categories above the top scale |
| `CategoryBudget`, `ProfileEdges` | `CategoryBound.baseline`, `anchors_total`, `category_bound`, `exists_edge` | At most `DF` total literal anchors; maximal category couplings lifted to the original full joint marginals |
| `SelectorGluing`, `SelectorLocal`, `LabelExtension` | `exists_good_law`, `exists_success`, `extend_success`, `extend_labels` | Joint law on the binary source hierarchy; positive-probability simultaneous service and literal compatibility; extend only chosen served literals, preserving zero-distance labels |
| `Selector`, `FixedSelector` | `local_selection`, `exists_selector`, `baseline_small`, `baselineSelector` | RS3–RS6: one map on the whole grid, coordinatewise `2`-Lipschitz, serving every justified width-D cross for every compatible law, fixing every exact Dirac profile; baseline `m=4FΓ`, `ε=1/(4F)` |
| `ReferenceHysteresis`, `SquaredObservation` | `nearest_close`, `update_close`, `absolute_drop`, `square_drop`, `innovation_identity`, `observed_reference_drop` | Fixed nearest-grid tie-breaking; retain within `η`, reset within `η/2`; absolute and squared potential drops; finite conditional squared-innovation identity |
| `FiniteFeatures`, `FeatureReferences` | `changes_variation`, `states_adapted`, `posterior_change_potential` | Deterministic reference count and Bayesian hidden-state potential for the **same** reference recursion, with no adaptedness assumption on hidden states |
| `ReferenceMovement` | `position_service`, `deterministic_movement`, `bayesian_movement` | Lemma 5.1: `C_R=2^(k+3)km` and `C_U=(64/3)k2^km²`, for every finite prefix and with no additive term |
| `CausalConverter`, `Checkpoint4` | `converter_run`, `converter_prefix`, `onlineConverter`, `baselineRule`, `baselineOnline`, `baseline_online_C_U`, `baseline_online_C_R` | The actual fixed state machine, legal service on all histories under the supplied-law service condition, and both movement bounds for its actual history costs |

The public baseline declarations use only finite coordinate ultrametrics, a
common start and `D>0`. Their law/process hypotheses are the mathematical
inputs of a converter: deterministic laws start at the Dirac start; Bayesian
laws are conditional laws of a hidden process starting there, with refining
finite observations. The online versions require the supplied current law to
serve its current request with probability at least `1−ε`. The Bayesian online
version identifies the supplied laws along actual histories with those
posteriors. Hidden realizations, future laws, and comparison couplings are never
inputs to `baselineRule`.

Three proof-design changes preserve the stated acceptance endpoints:

* Binary gluing gives a joint law with disagreement budget `(n−1)ηΓ` for `n`
  labels: retain the left child's representative as the parent and couple it
  to the right representative. This is stronger than the manuscript's
  `(2n−2)ηΓ`; the exported selector keeps exactly its stated parameter inequality.
  Only served literal assignments are Lipschitz, not entire sampled configurations.
* The deterministic reference bound telescopes an absolute-error potential
  instead of explicitly listing disjoint intervals between changes. It gives
  the same bound `Nα ≤ 2m∑|Δpα|`, including the first change.
* The Bayesian proof tracks `E∑cα(fα(Xₜ)−qα,ₜ)²` directly. Conditional variance
  cancels during reference updates; hidden movement increases this potential
  by at most twice the feature-variation bound. Its initial value is zero.
  This avoids a separate cumulative innovation budget and yields the stronger
  internal movement constant `(32/3)k2^km²`; the public endpoint retains the
  specified `C_U=(64/3)k2^km²`. The finite innovation identity and common energy
  maximum are also independently proved. No posterior-Wasserstein bound is
  substituted for hidden movement.

These converters are used by checkpoints 6–7 to construct competitive
algorithms on arbitrary finite input metrics. Exact real arithmetic and
classical finite choices remain within the agreed existence-only scope.

## Checkpoint 5: interval envelope and posterior tracker

The acceptance endpoints `posterior_tracker_service` and
`posterior_tracker_cost` in `Checkpoint5.lean` use the actual constructed rule.
The latter exposes the entire replacement trace in its cost and proves
`E[cost] ≤ B(θ) E[hidden movement]` together with `B(θ) < M`.
There is no assumed envelope, paying-replacement, termination, or movement
contract. The tracker works on any finite metric space, for every `θ > 0`
(hence in particular for the source's `0 < θ ≤ 1`).

| Modules | Main declarations | Source / verified obligation |
|---|---|---|
| `IntervalPolynomial`, `IntervalVertices` | `segment_expect`, `le_of_vertices`, `vertex_le_convolution` | Finite independent Bernoulli interpolation of the ratio polynomial; Boolean vertices bounded by retained-index convolutions, including zero ratios |
| `IntervalGrid`, `IntervalIntegral`, `IntervalBreakpoints`, `IntervalEnvelope` | `segment_ratios`, `rankIntegral_eq_grid`, `exists_breakpoints`, `ordered_cap_max_envelope`, `finite_ordered_cap_envelope`, `reciprocal_rank_envelope` | Lemma 6.1: actual interval integrals equal finite breakpoint sums; arbitrary ordered positive caps, ties, zero endpoints, finite nonnegative decreasing weight arrays; literal maximum convolution bound |
| `TrackerWeights`, `RankConvolution` | `denom_minimal`, `sum_by_blocks`, `A_square`, `L_square`, `convolution_le_four`, `L_lower`, `denominator_gt_four`, `gamma_pos`, `B_lt_M` | Corollary 6.2 and NI6–NI13: exact rank counts, harmonic/logarithmic estimates, convolution at most four, explicit positive constants and strict `B(θ) < M` |
| `OrderedPotential`, `PotentialIntegral`, `PotentialReplacement`, `PotentialEnvelope` | `potential_nonneg`, `potential_initial`, `potential_lipschitz`, `tail_integral`, `value_update_integral`, `value_update_le_rankIntegral`, `value_insert_zero` | Ordered distances retain name multiplicities; layer-cake identity, exact one-name potential change, Lipschitz bound and insertion decrease; distance ties handled by equality almost everywhere |
| `PayingReplacement` | `weighted_increment`, `weighted_at_inserted`, `paying_replacement` | Weighted averaging proves an actual paying replacement for every absent heavy point, using the envelope and the full finite law |
| `TrackerLoop` | `chooseMove`, `goodMove_rank`, `repair_spec`, `repair_length_le_rank`, `paidTrace_bound`, `update_covers` | Least admissible move in a fixed finite enumeration; strict descent on finite named tuples; terminating repair with every intermediate replacement charged |
| `TrackerProcess` | `replacement_trace_causal`, `pools_adapted`, `observed_expect`, `prefix_potential`, `prefix_cost`, `prefix_zero_cost`, `prefix_cost_lt` | One causal recursion for all prefixes; old pool fixed during hidden movement and observation; conditional expectation cancels; zero initial potential yields the strict cost coefficient and zero-hidden-movement case |
| `Checkpoint5` | `posterior_tracker_service`, `posterior_tracker_cost`, `baseline_pool_size` | Constructed tracker endpoints; `θ=1/(4FD)` gives exactly `M=4^(24FD)` |

The interval proof uses a simplification of the source's first reduction:
the common sorted breakpoint grid contains **both caps and endpoints**. Each
gap/cap quotient is still a multiaffine polynomial in consecutive grid ratios.
Consequently, no endpoint-maximizer argument is needed. Independent Bernoulli
interpolation reduces that polynomial to Boolean vertices. At each vertex,
each retained original name contributes at exactly one segment; the cap order
orders these segments, and later retained names remain active at earlier
segments. Decreasing weights bound the vertex by one convolution. This proves
the same general envelope directly, including tied caps and ratio-zero vertices;
no division by a zero ratio occurs.

`pools`, `repair`, and `stepCost` consume only the current law and preceding
pool. The complete replacement trace, pool, and charged cost are invariant under
changes to future laws. Observed pools are adapted; the hidden variables need
not be. The finite observation identity also includes impossible observation
classes through the existing normalized conditional-law fallback. The prefix
bound charges hidden-state movement, not posterior Wasserstein variation.
Names may coincide, and round trips during an update retain their full cost.

## Checkpoint 6: moving pools and fixed ultrametric geometry

This implements plan §§9–10, source Lemmas 7.1–7.2, §§8.1–8.3, and the
name-indexed encoding in §11.3. The public endpoints are
`fixed_pool_geometry` and `CodedProcess.verified` in `Checkpoint6.lean`.

| Modules | Main declarations | Verified obligation |
|---|---|---|
| `PoolKernel`, `PoolRationality` | `law`, `law_fix`, `law_support`, `law_rational` | Normalized physical-point kernel from named weights; coincident names; fixes represented points; rational probabilities for rational distances |
| `NormalizedWeights`, `PoolTransport` | `normalized_variation`, `maximal_named_cost`, `moving_retraction` | Explicit near/far couplings and `W₁(K_A x,K_B y) ≤ 18P (d(x,y)+max_j d(A_j,B_j))` |
| `KernelExtension`, `ProjectedPath`, `MovingPoolCertificate` | `extendedLaw`, `extendedLaw_posterior`, `extendedLaw_certificate` | One finite process built by optimal consecutive couplings and path gluing; original observations pulled back; full joint posterior, support, service, common start and movement for the same law |
| `PoolService`, `CodedPools` | `projectedLaw_formula`, `projected_service`, `codedRequest`, `serves_decode` | Original correlations retained; service at least `1−Dθ`; omit absent literals; nonempty request if `Dθ<1`; width at most D; decoding preserves service |
| `DistanceQuantizer` | `run_bounds`, `variation_bound`, `run_causal`, `dyadic_gap` | Source hysteresis, `d≤q≤8d`, factor-eight variation, transitions to/from zero, prefix causality |
| `SingleLinkage`, `LinkageThresholds` | `distance`, `physical_bound`, `strict_threshold`, `linkage_agreement` | Minimum bottleneck over simple name paths; strong triangle inequality; distortion P−1; unchanged strict classes above the largest changed scale |
| `RadialTarget`, `NameCode`, `CodeStability` | `NameMetric`, `isometry`, `stability` | Name-indexed P−1-coordinate radial code; exact isometry; paired temporal movement at most R |
| `QuantizedPools`, `FixedRadialTarget` | `catalogue`, `Target`, `code`, `code_initial` | Finite ultrametric target fixed from the original metric before requests or horizon; all code values belong to its catalogue |
| `PoolChangeBudget` | `entry_agreement`, `pair_charge`, `total_change_budget` | `ΣR ≤ 16(P−1)V`, with V the full sum of named endpoint movements |
| `OrderedDecoder`, `PoolEncoding` | `argmin_first`, `nonexpansive`, `temporal`, `decode_step`, `decode_encode`, `code_eq_iff` | Least-name ties; arbitrary target points allowed; physical cost at most `h+(P−1)(ρ+R)`; represented literals round-trip; identical codes iff coincident physical names |
| `PoolTraceMovement` | `finalPool_movement`, `movement_le_trace` | Endpoint movement is bounded by the full tracker replacement trace, including internal round trips |
| `ObservedCode`, `CodedProcess` | `encode_spec`, `decode_spec`, `posterior`, `movement` | Actual geometric maps depend only on the observed prefix; coded posterior is the pushforward of the full projected law; coded movement bounded by `144P(L+V_max)+8V_max+EΣR` |
| `Checkpoint6` | `fixed_pool_geometry`, `CodedProcess.verified` | Public geometry bundle and one joint certificate for the actual projected and encoded process |

The catalogue is zero plus all values `reset(dist x y)` for pairs of points in
the original finite metric. Every quantizer state either retains its previous
value or takes one of these reset values; every bottleneck and code radius is
zero or an attained entry. Thus the catalogue is fixed independently of all
future pools and horizons. Each original coordinate contributes **one** finite
ultrametric target; its P−1 internal radial coordinates do not increase k.

The factor-eight quantizer variation proof uses the equivalent credit
`8|current distance − distance at last reset|`. It telescopes the source's
reset-interval argument and handles zero transitions without exceptional
interval indexing. For reverse code isometry, the proof compares the least
names of the two strict distance classes and uses the larger leader's
coordinate. This implements the source's separating-child argument without
constructing a separate ball-tree data structure.

Normalized posterior equalities are stated on observation classes of nonzero
mass. On zero-mass classes, the library's normalized fallback can differ from
the displayed kernel mixture. The mass-weighted conditional identity is proved
for **every** class, and all almost-sure and expected-cost statements include
zero-mass outcomes correctly. Hidden paths need not be adapted; only the
pools and actual coding/decoding functions use the observed prefix.

## Checkpoint 7: physical transfer, minimax, replay, and strict closure

The main endpoint `baseline_finite : BaselineFiniteTarget` is proved without
selector, tracker, projection, minimax, or restart hypotheses. For every `k,D > 0`,
every family of finite metric spaces, and every prescribed starting configuration,
it gives one deterministic policy with

```text
∀ σ, ∀ P : Trace σ, algCost A σ ≤ C(k,D) * P.cost s.
```

The policy is fixed before `σ`; neither a horizon nor a prior is an input to it.
`baseline_finite_lazy` additionally gives the existing lazy semantics without
increasing cost. `ultrametric_finite` omits the representative transfer and proves
the strict factor `6*C_R*C_U = 1024*k^2*4^k*m^3` on finite ultrametrics.

| Modules | Main declarations | Verified obligation |
|---|---|---|
| `TransferGeometry`, `TransferConstants` | `encode_movement`, `decode_movement`, `auxiliary_bound`, `physical_bound` | Pathwise auxiliary/physical movement inequalities; `400*P^3*C` conversion constant |
| `MovingConverter` | `position`, `position_initial`, `position_causal`, `position_service`, `online` | One fixed law-only physical rule, same start, exact service, and prefix causality |
| `ObservedPools`, `PhysicalHidden` | `observedPools_spec`, `hiddenAux_posterior`, `hiddenAux_movement`, `expected_poolCost` | Actual observable tracker pools and a single joint hidden process, with its full posterior and expected movement |
| `AuxiliaryConversion`, `PhysicalConversion`, `BaselineTransfer` | `bayesian_movement`, `deterministic_movement`, `bayesian_online_cost`, `deterministic_online_cost` | Both passes for the same rule; factors `C_B=400*M^3*C_U` and `C_L=400*M^3*C_R` |
| `LegalSupply`, `HistoryObservation`, `CanonicalOffline` | `supply_prefix`, `prior_policy` | Canonical attained original-server optimum for each complete word; its full posterior on observed prefixes; legal completion of impossible histories |
| `FiniteMinimax` | `positive_square_step`, `exists_law` | Compact-simplex minimization of the squared positive part and an algebraic directional-decrease contradiction |
| `PolicyMixture` | `exists_full_length_of_prior`, `exists_prefix_of_prior`, `law_bound` | One mixture fixed before the word; every prefix covered by last-request padding, with the empty prefix handled separately |
| `DeterministicReplay` | `supply`, `horizon_bound`, `horizon_competitive` | Full current law of the virtual seed, without sampling; one policy family with strict prefix factor `C_H=C_L*C_B` |
| `BudgetFacts`, `BudgetSearch` | `exists_gap`, `first_miss_opt_pos`, `horizon_gap`, `Family.abort`, `fresh_exists`, `restartBudget_certificate` | Positive finite movement gap; first-miss budget; horizon safety; abort certificate; terminating natural-number search for a successful doubling |
| `BudgetState`, `BudgetSteps`, `BudgetRestart` | `active_length`, `return_cost`, `firstMiss`, `accept`, `restartEmpty`, `restartFresh`, `stepResult` | Fed words are subsequences of actual prefixes; hits stay put; rejected responses do not execute; returns and accepted responses are fully charged |
| `BudgetRemoval` | `run_invariant`, `run_cost`, `algorithm_bound`, `remove_horizon` | Actual deterministic fold over request history, including internal return charges; factor-six bound on every prefix |
| `UltrametricConversion`, `UltrametricClosure`, `Checkpoint7` | `ultrametric_finite`, `baseline_finite`, `baseline_finite_instance`, `baseline_finite_lazy` | Unconditional public endpoints and exact symbolic factors |

The two physical estimates use the same `MovingConverter.position` with one
fixed selector and tracker recursion. Comparison processes enter only their
proofs. Conditional-law identities are needed only on positive-probability
outcomes; `LegalSupply.complete` supplies a legal response at every other history.
The minimax proof minimizes on the row simplex, whose image is the convex hull
of rows. This proves exactly the requested finite minimax statement without a
numerical solver or a differentiability argument.

The restart state records the first budget, current budget, fed word, and all
charged movement. The first budget is the attained optimum of the single first
miss, computed from that current request. Later budgets never consult the actual
prefix optimum: rejection certificates use it only in the proof. Before any
response is executed, the cap is checked. On rejection the state returns to the
original start and doubles the budget. Further unsuccessful attempts at the
start execute no motion; a least successful doubling exists by the finite
singleton optimum and unboundedness of powers of two. If the pending request is
already served at the start, only the return is executed. All actual internal
movement is in the accounting total, and triangle inequality bounds the recorded
request-endpoint cost by that total. The invariant is

```text
chargedTotal ≤ 2*C*(currentBudget-firstBudget) + currentAttemptCost.
```

An abort certifies `currentBudget < OPT(actualPrefix)`, since the pending fed word
is a subsequence with the same start. This gives the final factor six. The finite
movement-gap proof also covers a singleton configuration space: its nontrivial
movement condition is vacuous. Horizon removal uses this explicit restart fold,
not a compactness argument over infinite policies.

All probabilities, selectors, and finite policies may use exact reals and
classical choice. The proved finite restart search terminates, but this does not
claim a rational executable implementation of the whole algorithm.

## Checkpoint 8: improved factors and arbitrary metric spaces

The final endpoints are `self_contained_finite`, `self_contained_finite_lazy`,
`baseline_arbitrary`, `self_contained_arbitrary`, `fsc_arbitrary`,
`self_contained_weighted`, and `fsc_standard_weighted`. The abstract theorem
`finite_to_arbitrary` applies to **any** uniform finite-metric factor, independent
of the coordinate cardinalities and spread. All policies are fixed before the
request word; the arbitrary-space policies are lazy and strictly competitive.

For the same geometric constant `F=F(k,D)`, the new parameters are

```text
a = (D*F) / k,  b = (D*F) % k,
G = (1+2*a)^(k-b) * (3+2*a)^b,
q = 6*F*D+1,  theta = 6/q,  epsilon = D*theta,
m = 2*F*q*G,  M = 4^q,
factor = 163840000*M^6*k^2*4^k*m^3.
```

Division in `a` is natural-number division. `BalancedParameters.fsc k` is this
factor with `D=k`; `G_standard` proves `G(k,k)=(1+2*F(k,k))^k`, and `fsc_formula`
expands the final factor independently of every metric input. The balancing
proof maximizes the product over a finite set of integer tuples, proves that a
maximizer uses the entire budget, and proves that shifting a unit between entries
differing by at least two strictly improves the product. Its minimum entry and
the count of larger entries recover the exact quotient/remainder formula.

| Modules | Main declarations | Verified obligation |
|---|---|---|
| `BalancedProduct`, `BalancedValue` | `exists_maximizer`, `maximizer_full`, `maximizer_balanced`, `balanced_value`, `product_le` | Lemma 11.1: exact balanced category bound for every integer tuple with total at most `DF` |
| `SelectionParameters`, `BalancedParameters` | `category`, `selector_budget`, `selector_small`, `tracker_exponent`, `pool_size`, `service_error_lt_one`, `G_standard`, `six_C_H` | GI1–GI9: `F*epsilon+(2F-2)*G/m=1-1/(F*q)<1`, `ceil(6/theta)=q`, `D*theta<1`, and the exact final factor |
| `ParameterizedTransfer`, `ParameterizedClosure` | `bayesian_online_cost`, `deterministic_online_cost`, `prior_policy`, `horizon_competitive`, `parameterized_finite` | The existing selector, same physical rule in both passes, minimax, replay, and charged restart construction instantiated at the new parameters |
| `RestrictedSpaces` | `liftRequest`, `serves_lift`, `lazyPath_supported`, `liftTrace_cost` | Preserve coordinate names, request widths, serving vertices, starts, and exact distances under subtype restriction |
| `RestrictedOffline` | `restrict_comparison`, `optimum_eq`, `optimum_eq_of_supported` | Lemma 12.1: lazify every unrestricted comparator, restrict it without cost increase, and prove both directions of optimum equality for any intermediate restriction |
| `RestrictedPolicies` | `extend`, `extendPos_liftWord`, `extend_cost` | One restricted policy extends legally to all histories and agrees exactly on supported histories and their costs |
| `FiniteRestriction` | `finite_space`, `word_supported`, `optimum_attained`, `lazy_optimum_attained` | One finite support for a whole finite family of words; attained lazy optimum on arbitrary original metric spaces |
| `ActionPolicy` | `option_surjective`, `algorithm_lazy`, `position_encode`, `position_congr`, `cost_congr` | Finite actions represent every lazy policy; each cost depends only on finitely many observed prefixes |
| `FiniteActionCompactness` | `exists_assignment` | Lemma 12.2 from the compact product of finite discrete action spaces and the finite intersection property |
| `Compactness` | `finite_family`, `finite_assignments`, `exists_assignment`, `finite_to_arbitrary` | Every finite family of constraints uses one consistent policy, then one global action assignment satisfies every word |
| `Checkpoint8`, `StandardCorollaries` | `self_contained_finite`, `self_contained_arbitrary`, `baseline_arbitrary`, `fsc_standard_weighted` | The self-contained improved factor and Theorem 12.3, with explicit standard requests, positive weights, lazy service, and zero additive term |

The restriction proof is established before compactness. A coordinate's finite
set contains its original start and every offered point in the chosen finite
family of words. Offline lazification remains in these sets and never increases
cost. For attainment, the implementation minimizes the finite family of restricted
serving traces and then lazifies a minimizer; the previously proved equality
identifies this minimum with the unrestricted optimum. `optimum_eq_of_supported`
also covers intermediate restrictions that are themselves infinite.

The compactness interface is proved for arbitrary history and constraint types,
with a finite action alphabet. A predicate depending on a finite set of action
coordinates is a closed cylinder: it is the preimage of a finite set of restricted
assignments. Tychonov compactness and the finite intersection property then give
one global assignment. The topology is only on actions, not on request points;
no compactness, boundedness, separability, countability, or finiteness hypothesis
is imposed on the original coordinate metrics.

The implementation proves the stronger extension for width-`D` crosses, using
`Fin D` to index each request's offered literals. Indices beyond the actual
cardinality repeat one legal option, and every offered option has an index.
For standard requests `D=k`. Histories include an unused action coordinate at
the empty history, which leaves the recursion and finite dependence unchanged.
A finite restricted policy is extended to all histories, lazified, and encoded
by these actions. Its costs on the selected words are bounded against the
**original** optimum using the restriction equality. Thus shared histories use
the same action before the final compactness step.

`fsc_standard_weighted` uses raw functions from lists of tuple requests to
original configurations. It explicitly states service, no movement on hits,
one requested-coordinate update on misses, and the weighted cost inequality
against every original-server trace from the same start. The arbitrary-space
conclusion is noncomputable mathematical existence; it makes no executable
implementation claim for infinite inputs.

## Representation decisions

* `Trace σ` stores a list of exactly `σ.length` serving positions, with legality
  enforced by `List.Forall₂`. The common start `s` is an explicit argument of
  `Trace.cost`. `Trace.vertices` restores the initial vertex, and
  `Trace.cost_eq_sum` proves equality with the usual sum on `Fin σ.length`.
  This representation makes subsequence shortcutting direct and prevents
  independent algorithm and comparator starts.
* `optCost` is an infimum so the same definition can later serve arbitrary
  spaces. On finite coordinates, `optCost_attained` proves it is the minimum
  of the nonempty finite trace family. No unattained-infimum assumption is used
  in the finite target.
* `HorizonAlg.pos` has a bounded-history domain, rather than an infinite function
  with a bounded legality condition. This gives actual finite policy tables for
  minimax. `extend` fills other histories legally; `OnlineAlg.restrict_cost`
  verifies that this does not alter any cost through the horizon.
* `bounds D k` stores `B₀, …, Bₖ₋₁` by prepending to an already constructed tail.
  `Q` renames the source's `N`. The factor is symbolic, not numerically expanded.
* `JointLawRule` instantiates `CausalRule` with full joint configuration laws.
  Checkpoint 4 discharges `toOnlineAlg` service from the supplied-law near-service
  hypothesis, and connects its state machine to both conversion estimates.
* A `Coupling p q` stores a joint law and its two marginal equalities. `ofMatrix`,
  `row_sum` and `col_sum` identify this with the plan's matrix representation.
  Compactness is proved directly for the nonnegative, marginal-constrained
  matrix set inside the coordinatewise interval `[0,1]`.
* `transportCost` and `W1` take an explicit cost function. Applying them to
  configurations therefore does not silently use the ambient maximum metric
  instead of the required sum metric.
* `OrderedTree` records a finite rooted tree by successively attaching a vertex
  to an existing vertex. Gluing quantifies over every such tree, with no depth
  or branching bound; a chronological path is a specialization.
* Conditioning uses the original law as its default normalized fallback.
  `conditionWith` also permits an arbitrary normalized fallback and proves its
  mass-weighted identity, including impossible events. `tower_weighted` holds
  for all observation classes; `tower` divides only when the class has nonzero
  probability.
* Products of coordinate laws are used only for explicitly independent draws.
  Applying coordinate kernels mixes these conditional products against the
  **full** original law. The audit includes a correlated two-bit law that is
  provably different from the product of its marginals.

## Separate optional branches

No mathematical-existence obligation remains in checkpoints 1–8. Rational
executable extraction, the conditional classical-server refinement (`fcl`), and
the optional geometric obstruction are separate and currently unimplemented.

The plan's prioritized profile-rank induction is now proved and used in the
finiteness endpoint. The interval-envelope inequality is now proved and used
by the tracker. The code-stability lemma is now proved and used by the fixed
geometry and coded-process endpoints. Corollary 3.6's
probabilistic near-cover wrapper is not yet exported separately; the proved
local-to-global theorem is now used by the completed selector.

## Validation

From the repository root:

```bash
bash formalization/check.sh
```

This builds both libraries and runs [`Audit.lean`](Audit.lean),
[`UpperAudit.lean`](UpperAudit.lean), and [`CombinedAudit.lean`](CombinedAudit.lean).
The combined audit proves exact agreement of the two real-line models' service,
starting positions, online costs, and feasible comparator costs, then derives
`H(k) ≤ fsc(k)` from the lower and upper algorithmic endpoints themselves.
The upper audit checks inhabited requests,
policies and comparators, finite horizon tables, zero-cost service, and all
upper-library declarations' transitive axioms, including private helpers.
It also verifies that the optimal path theorem actually uses the proved
minimization, tree gluing and conditional-kernel ingredients. Two semantic
examples distinguish correlated laws from products and predictive laws from
posteriors after revealing a stationary hidden bit.
For checkpoint 3, the audit independently expands the finiteness endpoint into
literal labelled service and coordinate-distance inequalities, checks empty
crosses and contradictory labels at zero pseudodistance, and verifies 15
required geometric/numerical construction ingredients in the endpoint's actual
dependency closure.
For checkpoint 4, the audit expands the selector quantifiers and both physical
movement statements, identifies the actual state-machine outputs with those
positions, and checks zero expected movement for a hidden process stationary
at its known start. It checks **23** required construction ingredients in the
Bayesian online endpoint and **9** in the deterministic online endpoint.
For checkpoint 5, the audit checks coincident representative names, full charges
for a round trip, and zero expected cost for a stationary hidden process. It
verifies **22** required interval, numerical, replacement, termination and
posterior-accounting ingredients in `posterior_tracker_cost`'s dependency closure.
For checkpoint 6, it verifies **21** required moving-pool process ingredients
and **19** fixed-geometry ingredients. It also checks that the target is finite
and ultrametric, coincident names have identical codes exactly when their
physical positions coincide, arbitrary target points decode at a coincident
pool, represented points round-trip, and the quantizer returns to zero.
For checkpoint 7, `baseline_literal` derives an unconditional raw-history
statement against every original serving path, with the same start and explicit
coordinate movement sums. The audit also checks zero optimum and horizon safety.
Dependency checks require the main theorem to use 48 named construction
ingredients, and the ultrametric theorem to use 8; these include both actual
conversion passes, minimax, replay, terminating budget search, and charged returns.
For checkpoint 8, the audit independently expands the final arbitrary-space
result into raw history functions and original serving paths, both with and
without weights. It checks the zero-optimum case, unrestricted lazy optimum
attainment, and a concrete real-line instance. The final theorem must use 46
named balancing, conversion, restriction, action, and compactness ingredients;
the standard weighted corollary must use 7 required ingredients. All prior
checkpoint checks remain enabled.
Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

Checkpoint-1 validation completed on 2 November 2026: the combined build and both
audits passed without warnings. Its upper audit covered **401 declarations** (including
generated helpers and audit declarations); the existing lower audit covered
**907 declarations** and its 18 required construction dependencies. No admitted
proofs or custom axioms were found. Whitespace checks passed for all new files.

Checkpoint-2 validation completed on 2 November 2026: `bash formalization/check.sh`
passed without warnings or errors. The upper audit now covers **709 declarations**
and verifies all five required construction ingredients in the optimal-path
theorem's dependency closure. The lower audit still covers **907 declarations**
and all 18 required lower-bound construction ingredients. All declarations use
only the three permitted logical axioms. Source whitespace and proof-token
checks passed; no admitted proofs, custom axioms, or unchecked native decisions
were introduced.

Checkpoint-3 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings or errors. The combined
build covered 7,410 jobs. The upper audit covers **1,034 declarations**, checks
all **15** required finiteness construction ingredients and the five existing
optimal-path ingredients, and accepts only `propext`, `Classical.choice`, and
`Quot.sound`. The lower audit still covers **907 declarations** and all 18
required lower-bound construction ingredients. `git diff --check` and the
whitespace/proof-token scan passed; no admitted proofs, custom axioms, or
unchecked native decisions were introduced.

Checkpoint-4 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings or errors. The upper audit
covers **1,432 declarations** and verifies **23** Bayesian-converter and **9**
deterministic-converter construction dependencies, in addition to the existing
15 finiteness and 5 optimal-path ingredients. All declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The lower audit remains at
**907 declarations** and 18 required construction dependencies. Literal
selector/movement statements, state-machine agreement and zero-cost stationary
hidden paths pass. `git diff --check`, the source proof-token scan, and the
whitespace scan of all 56 upper-library/audit/progress files passed.

Checkpoint-5 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings or errors (7,449 build jobs).
The upper audit covers **1,767 declarations** and checks all **22** new tracker
construction ingredients, alongside the existing 23 Bayesian-converter,
9 deterministic-converter, 15 finiteness and 5 optimal-path ingredients. The
lower audit remains at **907 declarations** and 18 required construction
dependencies. All declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. `git diff --check` and the whitespace/proof-token scan of all
**72** upper-library/audit/progress files passed. No admitted proofs, custom
axioms, or unchecked native decisions were introduced.

Checkpoint-6 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings or errors (7,473 build jobs).
The upper audit covers **2,252 declarations**, including private and generated
helpers, and checks all **21** moving-pool process and **19** fixed-geometry
construction dependencies, alongside every previous checkpoint's dependency
checks. The lower audit remains at **907 declarations** and 18 required
construction dependencies. Only `propext`, `Classical.choice`, and `Quot.sound`
occur as axioms. `git diff --check`, the proof-token scan, and the whitespace
scan of all **96** upper-library/audit/progress files passed. No admitted proofs,
custom axioms, or unchecked native decisions were introduced.


Checkpoint-7 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings (**7,497 build jobs**).
The upper audit covers **2,638 declarations**, including private and generated
helpers, and permits only `propext`, `Classical.choice`, and `Quot.sound`.
The unconditional baseline endpoint passes its **48-ingredient** dependency
check, and the ultrametric corollary passes its **8-ingredient** check. Every
previous upper dependency check and the unchanged lower audit (**907 declarations**,
18 construction ingredients) pass. Source scans found no proof admissions,
custom mathematical axioms, or unchecked native proof evaluation. Whitespace
checks pass for all 119 upper-library/audit Lean files and the tracked diff.


Checkpoint-8 validation completed on 2 November 2026:
`bash formalization/check.sh` passed without warnings (**7,512 build jobs**).
The upper audit covers **2,894 declarations**, including private and generated
helpers, with only `propext`, `Classical.choice`, and `Quot.sound`. The final
self-contained arbitrary-space theorem passes its **46-ingredient** construction
check; the standard weighted theorem passes its **7-ingredient** check. Every
previous upper check and the unchanged lower audit (**907 declarations**, 18
construction ingredients) pass. The raw arbitrary-space and weighted statements,
zero-optimum behavior, unrestricted lazy attainment, and real-line instance all
compile. Source scans found no proof admissions, custom mathematical axioms, or
unchecked native proof evaluation. Whitespace checks pass for all **134** upper
library/audit Lean files and the tracked diff. Checkpoint 8 adds 15 modules with
1,258 Lean lines; the pinned toolchain and mathlib revision are unchanged.

## Whole-project review: 2 November 2026

No correctness gap was found in the agreed lower- and upper-bound endpoints.
No existing theorem statement or library proof needed correction. The review
checked the manuscript constants and quantifier order, the independent literal
endpoint statements, and the interfaces most susceptible to a weaker formal
statement: causal histories, common starts, exact coordinate-sum costs,
unrestricted comparators, unfinished adversarial blocks, zero optimum, full
joint posteriors, charged restarts, and finite-restriction benchmark equality.
The main theorems have no remaining construction or classical-server hypotheses.

An additional permanent check, [`CombinedAudit.lean`](CombinedAudit.lean), now
translates the upper policy on real lines into the lower library's algorithm
type. It converts every feasible lower comparator with exactly the same cost
and proves equality of the two online costs. Thus `upper_bound_in_lower_model`
has the original lower-model semantics and a zero additive term. The theorems
`lower_le_upper` and `tower_le_upper` derive `H(k) ≤ fsc(k)` for `k ≥ 2` and
`tower(k) ≤ fsc(k)` for `k ≥ 3` by applying both algorithmic endpoints. The audit
checks those dependencies and the axioms of all 16 new declarations.

Validation performed for this review:

* Recompiled all **160 library modules** (17,343 source lines) in dependency
  order into a fresh temporary output directory, with the normal project's
  compiled-output directory removed from `LEAN_PATH`. Both existing audits
  then passed against those fresh artifacts. Every library module is reachable
  from one of the two library roots; none is omitted from the normal build.
* Checked all nine dependency checkouts against their manifest revisions; all
  match and have no tracked modifications. Lean remains 4.24.0 and mathlib
  remains `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
* Ran `bash formalization/check.sh`: **7,512 build jobs** and all three audits
  passed without warnings or errors. The lower and upper axiom audits still
  cover **907** and **2,894** declarations, including private helpers. All
  construction-dependency checks pass. The only axioms found are `propext`,
  `Classical.choice`, and `Quot.sound`.
* Scanned all **163 Lean source files** for proof admissions, custom axioms,
  unchecked proof evaluation, and trailing whitespace; no issues were found.
  `git diff --check` also passes.

This verifies the agreed mathematical-existence scope. Rational executable
extraction, the optional classical-input factor `fcl`, and the separate
geometric obstruction remain unimplemented as documented above; none is an
assumption of the proved baseline or self-contained upper bound.
# Palomar preparation (3 November 2026)

Migrated the proof development to Lean 4.35.0-rc2 and matching mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, as required by Palomar's current minimum.
All source modules now use `module`, public interfaces and exposed definitions.
The migration repairs changed library APIs and preserves the original elaboration
behavior where needed. `tower` and `Constants.bounds` use explicit `Nat.rec`
with proved defining equations to avoid module-local matcher reuse in Comparator.

Added independent `Challenge.lean`, proof-only `Solution.lean`, `comparator.json`,
v0.4 metadata, root Apache-2.0 license, a local preflight and a reproducible
`verify-palomar.sh`. See `PALOMAR.md` for the precise submitted claims and intake
instructions. Credits currently name Marek Elias, as instructed. No public
submission or registration has been made.

Updated the audits for Lean's new module and axiom APIs. `AuditSupport.lean`
imports all project proof bodies, traverses their actual dependencies, and uses
Lean's public transitive axiom collector for external dependencies. It also
traverses the product compactness instances to retain the Tychonoff dependency
check. It is not imported into Solution or either proof library.

Validation: complete build and all three audits passed; lower/upper namespaces
contain 962/2,959 audited declarations and the combined audit contains 16.
All required construction checks passed, with only the standard three axioms.
Sandboxed Comparator matched both statements, and con-ron, NanoDa and Lean's
default kernel accepted the exported solution. Metadata JSON schema, local
source preflight (166 Lean files) and whitespace checks passed. Challenge has
160 lines and only its two intentional statement holes; proof admission counts
exclude that independent specification file. Deprecation/style warnings remain.

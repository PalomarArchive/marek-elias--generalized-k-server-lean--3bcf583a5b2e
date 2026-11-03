# Palomar submission preparation

The selected Lake project is `formalization`, within
`https://github.com/marek-elias/generalized-k-server-lean`.
This is the substantive proof development, not a wrapper around another repository.

## Claims to review

[`Challenge.lean`](Challenge.lean) imports only mathlib and independently states:

1. `GeneralizedKServer.TowerLowerBound.full_line_tower_lower_bound`: on `k ≥ 3`
   real lines, every deterministic online policy fails every nonnegative ratio
   strictly below `tower k`, even when an arbitrary additive constant is allowed.
   Here `tower 0 = 1` and `tower (j+1) = 2^(tower j)`. Costs sum coordinate travel;
   a request is served by matching at least one coordinate. All paths start at zero.
2. `GeneralizedKServer.UpperBound.fsc_standard_weighted`: for `k > 0`, arbitrary
   metric spaces, positive fixed weights and a prescribed start, a lazy causal
   policy exists whose weighted cost is at most the explicitly defined `fsc k`
   times every feasible comparison path's cost. There is no additive constant,
   horizon input, extra server or auxiliary-space comparator. The result is
   mathematical existence; executable extraction and running-time bounds are
   not claimed.

3. `GeneralizedKServer.UpperBound.refined_tower_standard_weighted`: for `k ≥ 2`,
   the same arbitrary-space, positive-weight, prescribed-start and lazy strict
   guarantee with factor `tower(k+4)`. The proof discharges the entire refined
   construction; no conversion or finiteness certificate is an input.

The upper statements encode tuple requests as finite sets of coordinate/point
pairs. `tupleCross` includes exactly the requested point for each coordinate;
`Trace.legal` requires one matching coordinate at each step. Its path omits the
initial vertex, but `weightedTravelCost` starts at the prescribed configuration.
The lower trace includes that initial vertex explicitly. `CombinedAudit.lean`
proves the agreement of the models and costs.

The Challenge's three `sorry`s are deliberate statement holes required by the
Challenge/Solution workflow. Every supporting definition is explicit, including
the upper-bound recurrence. There are no definition holes. `Solution.lean`
imports the proved declarations of the same names. Never import Challenge into
Solution or into a proof audit. The metadata's zero admission counts refer to
the proof development, excluding Challenge.

The stronger lower `H(k)` and finite-support theorems and the more general
bounded-cross upper theorem remain in the library. They are not separate
Comparator claims in this submission. The optional classical-server refinement,
geometric obstruction, randomized results and rational executable implementation
are not claimed.
The deterministic refinement described by the private manuscript
`tower_height_refinement.pdf` is proved in the library. The manuscript and
planning PDFs are not distributed. The public account is
[`docs/results.pdf`](../docs/results.pdf), with LaTeX source alongside it.
Other branches of the private manuscripts are outside the theorem scope.

## Toolchain and validation

Palomar's [submission requirements](https://palomar-registry.org/how-to-submit)
and [minimum toolchain](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json)
were checked during preparation on 3 November 2026. The project uses
`leanprover/lean4:v4.35.0-rc2`, matching mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The committed manifest pins transitive
dependencies. Every submitted Lean source uses the module system.

From a clean checkout with the pinned toolchain installed:

```sh
cd formalization
lake exe cache get
bash verify-palomar.sh
```

`verify-palomar.sh` runs local source/configuration checks, builds the libraries,
runs the namespace/dependency/semantic audits and all six refinement audits, and runs the toolchain's
sandboxed Comparator with NanoDa and con-ron registered as additional independent
kernels, following the official starter's verification script. It requires
Python 3.11+, `bubblewrap` and working user namespaces. It does not disable the
Comparator sandbox. The local preflight is deliberately narrower than Palomar's
official intake and editorial checks.

The module migration makes required declarations and definition bodies public.
Some proofs explicitly retain the old elaboration transparency settings and use
`simpa ... using!` for the former definitional-equality behavior. These affect
proof elaboration, not the kernel's acceptance criteria or permitted axioms.

Metadata is in [`formalization.yaml`](formalization.yaml), using the
[v0.4 standard](https://github.com/mathlib-initiative/formalization.yaml).
The root [`LICENSE`](../LICENSE) declares Apache-2.0. Formalization authors follow the names and order in
`preliminary_authors.txt`, without email addresses. Marek Elias remains the sole
responsible maintainer. Source-manuscript credits currently name Marek Elias. AI assistance is disclosed
separately. No independent human peer review is asserted.

### Local validation record, 3 November 2026

The following records the initial submission preparation, before the later
coordinate-core, support-bound, refined-finiteness, online-integration and numerical
tower-bound checkpoints. Checkpoints 1–5 added eighteen library modules and five
audits without changing the advertised claims. Checkpoint 6 adds the final
arbitrary-space/weighted theorem as a third claim; its current validation is
recorded below and in
[`PROGRESS.md`](PROGRESS.md).

- Full build: passed (9,096 Lake jobs including dependencies and audit support).
- Lower namespace audit: 962 declarations, all 18 required construction ingredients.
- Upper namespace audit: 2,959 declarations, all endpoint and intermediate
  construction checks, including the 46-ingredient arbitrary-space check.
- Combined semantic audit: 16 declarations; exact agreement of online and
  offline costs and both endpoint dependencies.
- The three audits found only `propext`, `Classical.choice` and `Quot.sound`.
- Sandboxed Comparator: both advertised theorem statements matched; con-ron,
  NanoDa and Lean's default kernel each accepted the solution. Final result:
  `Your solution is okay!`
- Local source/configuration preflight: passed for 166 Lean files. Challenge
  is 160 lines and 5,750 bytes, imports only mathlib, and has no definition holes.
- Metadata: passed the published v0.4 JSON schema. `git diff --check` passed.

The migration still produces non-fatal deprecation/style warnings. The original two
Challenge statement holes produce the expected warnings when Challenge is built;
the proof libraries and audits contain no admissions. These results describe the
prepared working tree, not an already registered or immutable public snapshot.

### Checkpoint 6 validation, 3 November 2026

The completed deterministic refinement was checked with
`bash formalization/verify-palomar.sh`:

- Full build passed (9,117 Lake jobs), and all nine audits passed.
- Namespace scans covered 962 lower-bound, 3,410 upper-bound and 19 combined
  semantic declarations. The final refined endpoint contains all 32 required
  construction ingredients. Only `propext`, `Classical.choice` and `Quot.sound`
  occur in the audited proof dependencies.
- Sandboxed Comparator matched all three advertised statements. Con-ron
  accepted 44,388 declarations; NanoDa and Lean's default kernel also accepted
  the exported solution. Final result: `Your solution is okay!`
- Local preflight passed for 193 Lean files. Challenge is 176 lines and
  6,658 bytes, imports only mathlib, and contains only its three deliberate
  statement holes, with no definition holes.
- Metadata passed the v0.4 JSON schema; `git diff --check` passed.

The new proof modules have no admissions. Existing migration deprecation/style
warnings remain non-fatal. These checks validate the working tree; no submission
was registered and no public snapshot was published by this checkpoint.

## Final snapshot and intake

Preparation does not publish or register a submission. Before intake:

1. Review the three independent statements and the metadata, including authorship.
2. Commit and push all intended source, configuration, metadata, documentation
   and license changes. Include the new Challenge/Solution files and scripts.
   Do not include `.tools`, `.lake` or local verification logs. The existing
   `formalization.tgz` is not the submission source; Palomar checks Git files.
3. Record the full 40-character SHA from `git rev-parse HEAD` and ensure that
   commit is publicly available on GitHub. A dirty checkout is not a snapshot.
4. Use repository `https://github.com/marek-elias/generalized-k-server-lean`, project
   path `formalization`, and the default project-local `comparator.json` and
   `formalization.yaml`. If using explicit paths, follow the intake protocol's
   current path rules rather than guessing their base directory.
5. Follow the [machine intake protocol](https://submit.palomar-registry.org/llms.txt)
   or the human submission form. Repository-control verification and registration
   are separate from local preparation. Review the registry's returned report
   before authorizing permanent registration.

The final public SHA cannot be recorded until these changes have been committed
and pushed. Palomar's own verification and editorial review remain authoritative
for whether that snapshot is ready for registration.

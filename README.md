# Generalized k-server Lean formalization

Lean proofs of the deterministic generalized k-server tower lower bound and
strict weighted upper bounds, including the refined tower(k+4) guarantee.

The [problem and theorem statements](docs/results.pdf) give a short account
with prior-work references and no proofs ([LaTeX source](docs/results.tex)).
Rebuild it with `python3 formalization/scripts/build-statement-pdf.py`
using Tectonic, XeLaTeX or LuaLaTeX, with the Adwaita Mono font installed.
The build checks the appendix's three verbatim Lean declarations against
`formalization/Challenge.lean` before compiling.

The Lake project is in [`formalization/`](formalization/README.md).
See [`formalization/PALOMAR.md`](formalization/PALOMAR.md) for the three submitted
claims, validation records, and Palomar intake instructions. The author list and
Apache-2.0 license are included here. The private manuscript and planning PDFs
are not distributed; the public statement note is `docs/results.pdf`.

With the pinned Lean toolchain installed, run:

```sh
cd formalization
lake exe cache get
bash verify-palomar.sh
```

The verification scripts also recognize the migrated local toolchain under
`.tools/`. Local tools and build caches are excluded from Git.
This move does not publish or register a submission.

The companion research repository is
https://github.com/marek-elias/generalized-k-server.

#!/usr/bin/env python3
"""Read-only local checks; excludes ignored tools/caches as the Git snapshot does.

This is not a substitute for Palomar's official metadata and intake validators.
"""
import json
from pathlib import Path
import re
import subprocess
import tomllib

project = Path(__file__).resolve().parents[1]
root = project.parent
paths = subprocess.check_output(
    ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=root
).decode().split("\0")
sources = sorted({root / p for p in paths if p.endswith(".lean")})
assert sources, "No Lean sources found"
for path in sources:
    assert not path.is_symlink(), f"Lean symlink: {path}"
    text = path.read_text()
    assert len(text.splitlines()) <= 10000, f"Source too long: {path}"
    assert re.match(r"\s*module\b", text), f"Missing module header: {path}"
    if path != project / "Challenge.lean":
        # Remove comments before the lexical admission check. The Lean audits
        # additionally inspect actual declarations and transitive axioms.
        code = re.sub(r"/-[\s\S]*?-/", "", text)
        code = re.sub(r"--[^\n]*", "", code)
        code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
        assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", code), path
challenge = (project / "Challenge.lean").read_bytes()
assert len(challenge) <= 100 * 1024 and len(challenge.splitlines()) <= 1000
imports = re.findall(r"^(?:public )?import (.+)$", challenge.decode(), re.M)
assert imports == ["Mathlib"], f"Unexpected Challenge imports: {imports}"
config = json.loads((project / "comparator.json").read_text())
assert set(config) <= {
    "challenge_module", "solution_module", "theorem_names",
    "definition_names", "permitted_axioms", "enable_nanoda",
}
assert config["theorem_names"] and not config["definition_names"]
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
lake = tomllib.loads((project / "lakefile.toml").read_text())
assert not (project / "lakefile.lean").exists()
mathlib = next(p for p in lake["require"] if p["name"] == "mathlib")
manifest = json.loads((project / "lake-manifest.json").read_text())
resolved = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == resolved["rev"]
for package in manifest["packages"]:
    assert package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"])
toolchain = (project / "lean-toolchain").read_text().strip()
assert toolchain == "leanprover/lean4:v4.35.0-rc2"
dependency_toolchain = project / ".lake/packages/mathlib/lean-toolchain"
if dependency_toolchain.exists():
    assert dependency_toolchain.read_text().strip() == toolchain
assert "Apache License" in (root / "LICENSE").read_text()
assert (project / "formalization.yaml").is_file()
print(f"Local Palomar preflight PASS: {len(sources)} Lean files; "
      f"Challenge {len(challenge.splitlines())} lines, {len(challenge)} bytes")
print("Metadata schema/editorial checks and immutable public commit are separate requirements.")

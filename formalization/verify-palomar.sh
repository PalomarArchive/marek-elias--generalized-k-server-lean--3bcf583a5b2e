#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -x ../.tools/lean-4.35.0-rc2-linux/bin/lake ]]; then
  export PATH="$PWD/../.tools/lean-4.35.0-rc2-linux/bin:$PATH"
fi
python3 scripts/palomar-preflight.py
bash check.sh

# Palomar supplies these two bundled independent kernels itself. Keep the
# submitted configuration free of the verifier-only external_kernels field.
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing tool: $tool" >&2; exit 1; }
done
command -v bwrap >/dev/null
config=$(mktemp "${TMPDIR:-/tmp}/generalized-k-server-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys
source, destination, prefix = sys.argv[1:]
config = json.loads(pathlib.Path(source).read_text())
assert "external_kernels" not in config
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config) + "\n")
PY
lake comparator --config "$config"

#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -x ../.tools/lean-4.35.0-rc2-linux/bin/lake ]]; then
  export PATH="$PWD/../.tools/lean-4.35.0-rc2-linux/bin:$PATH"
fi
lake build TowerLowerBound UpperBound Solution AuditSupport
lake env lean Audit.lean
lake env lean UpperAudit.lean
lake env lean CombinedAudit.lean
lake env lean ConventionAudit.lean
lake env lean CoreAudit.lean
lake env lean SupportAudit.lean
lake env lean RefinedFinitenessAudit.lean
lake env lean RefinedOnlineAudit.lean
lake env lean RefinedTowerAudit.lean
lake env lean RefinedFinalAudit.lean

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# `lake env lean` does not apply [leanOptions] from lakefile.toml. Pass the options that
# affect elaboration; some proofs need maxSynthPendingDepth = 3.
lean_opts=(-DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false)

audit_dir=$(mktemp -d)
trap 'rm -r -- "$audit_dir"' EXIT
cat ConvexGaussian.lean scripts/AuditConvexGaussian.tail.lean > "$audit_dir/ConvexGaussianAudit.lean"

lake env lean "${lean_opts[@]}" scripts/AuditLibrary.lean
lake env lean "${lean_opts[@]}" -j2 -DmaxErrors=0 "$audit_dir/ConvexGaussianAudit.lean"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
# With a local mathlib cache set PACKAGES to the directory containing mathlib,
# batteries and the other packages. Otherwise supply a working LEAN_PATH.
build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -rf -- "$build"' EXIT
if [[ -n "${PACKAGES:-}" ]]; then
  [[ "$(git -C "$PACKAGES/mathlib" rev-parse HEAD)" == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
  export LEAN_PATH="$build"
  for lib in "$PACKAGES"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
else
  export LEAN_PATH="$build:${LEAN_PATH:?provide PACKAGES or LEAN_PATH}"
fi
lean --version | tee "$build/version"
grep -q 'version 4.33.1,' "$build/version"
for src in Pattern Width Bound Window Realization; do
  echo "Checking $src"
  lean -j1 -DwarningAsError=true -o "$build/$src.olean" "$src.lean"
done
lean -j1 -DwarningAsError=true Audit.lean > "$build/audit"
cat "$build/audit"
python3 - "$build/audit" <<'PY'
from pathlib import Path
import sys
names = [l.split()[-1] for l in Path("Audit.lean").read_text().splitlines()
         if l.startswith("#print axioms ")]
results = [l for l in Path(sys.argv[1]).read_text().splitlines() if "depends on axioms" in l]
expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if len(names) != 15 or results != expected:
    raise SystemExit("Axiom inventory mismatch")
PY
python3 check.py

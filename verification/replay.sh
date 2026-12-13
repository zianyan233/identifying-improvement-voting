#!/usr/bin/env bash
# Sequential fresh outputs. --local uses preinstalled pinned Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp -d)"
finish() { rm -rf -- "$tmp"; }
trap finish EXIT
for check in triples bandwidth profiles rowspace; do
  python3 -B "verification/$check.py" > "$tmp/$check.json"
  diff -u "verification/$check.json" "$tmp/$check.json"
  echo "$check matches"
done
if [[ "${1:-}" == '--python' ]]; then exit 0; fi
(
  cd lean
  export LEAN_NUM_THREADS=1
  lean --version | grep -F 'version 4.33.1,'
  case "${1:-}" in
    --local) : "${LEAN_PATH:?Set LEAN_PATH to pin-matched dependency paths}" ;;
    '') export LEAN_PATH="$(lake env printenv LEAN_PATH)" ;;
    *) echo "usage: bash verification/replay.sh [--python|--local]" >&2; exit 2 ;;
  esac
  export LEAN_PATH="$tmp:$LEAN_PATH"
  for unit in Feedback Positional Winners Alternating Columns Exceptional Small Guarantees ScoreGame Transport Bandwidth Unscaled; do
    lean -j1 -DwarningAsError=true -o "$tmp/$unit.olean" "$unit.lean"
    echo "$unit passed"
  done
  lean -j1 -DwarningAsError=true Probes.lean > "$tmp/axioms.txt"
)
diff -u verification/axioms.txt "$tmp/axioms.txt"
python3 - "$tmp/axioms.txt" <<'PY'
import sys,re
from pathlib import Path
from collections import Counter
expected=[x.split()[-1] for x in Path('lean/Probes.lean').read_text().splitlines()
          if x.startswith('#print axioms ')]
lines=Path(sys.argv[1]).read_text().splitlines()
allowed={'propext','Classical.choice','Quot.sound'}
observed=[]
for z in lines:
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",z)
    if m is None: raise SystemExit('unexpected axiom line: '+z)
    observed.append(m.group(1))
    if m.group(2) and not set(m.group(2).split(', '))<=allowed:
        raise SystemExit('unexpected axiom: '+z)
if not expected or len(set(expected))!=len(expected) or Counter(expected)!=Counter(observed):
    raise SystemExit('incomplete axiom checks')
print(len(observed),'standard-only reports')
PY

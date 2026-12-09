#!/usr/bin/env bash
# Run from linux-run with the Lean 4.12.0 installation available.
set -euo pipefail
leanbin=${LEAN:-../.lean-tools/lean}
out=results/upper_v2
mkdir -p "$out/.native"
work=$(mktemp -d "$out/.native/lean-build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
prefix=$("$leanbin" --print-prefix)
case "$("$leanbin" --version)" in *"version 4.12.0,"*) ;; *) exit 1 ;; esac
"$leanbin" -DwarningAsError=true --root=lean -o "$work/UpperBoundV2.olean" \
    -c "$work/UpperBoundV2.c" lean/UpperBoundV2.lean > "$work/axioms.txt"
LEAN_PATH="$work" "$leanbin" -DwarningAsError=true --root=lean \
    -c "$work/ReplayRecordV2.c" lean/ReplayRecordV2.lean
python3 - "$work/axioms.txt" <<'PY'
from pathlib import Path
import re,sys
source=Path("lean/UpperBoundV2.lean").read_text()
names=set(re.findall(r"^(?:private )?theorem (\w+)",source,re.M))
expected={"propext","Classical.choice","Quot.sound"}
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    match=re.fullmatch(r"'[^']*TwoBasisV2\.(\w+)' (does not depend on any axioms|depends on axioms: \[(.*?)\])",line)
    if not match or match[1] in seen:
        raise ValueError(line)
    if match[3] and set(match[3].split(", "))-expected:
        raise ValueError("unexpected axiom: "+line)
    seen.add(match[1])
if seen!=names:
    raise ValueError("missing axiom reports: "+str(names.symmetric_difference(seen)))
print(f"{len(seen)} theorem axiom reports checked")
PY
"${CC:-gcc}" -O2 -I"$prefix/include" "$work/UpperBoundV2.c" "$work/ReplayRecordV2.c" \
    -L"$prefix/lib/lean" '-Wl,-rpath,$ORIGIN/../../../.lean-tools/lean-4.12.0/lib/lean' \
    -Wl,-rpath,"$prefix/lib/lean" -lleanshared -lm -o "$work/ReplayRecordV2"
mv -- "$work/axioms.txt" "$out/lean_axioms.txt"
mv -- "$work/ReplayRecordV2" "$out/ReplayRecordV2"
sha256sum "$out/ReplayRecordV2"

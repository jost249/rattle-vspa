#!/bin/bash
# Mirror test of the kernels over lines (`Kernels.line_k` and `Kernels.with_k` with the records of src/LineKernels.antt) against Lean's `LineKernel.g` and `CountKernel.g`. See lines.py.
#   lines.sh ANTT LEAN_LIB KERNELS [SEED]
# LEAN_LIB: as for run.sh, with VspaModel/Backend/CountKernel.olean. KERNELS: a folder with the compiled modules of kernels/ (`make -C kernels/cmul_conj prove` and so on), or several with `:` between them.
# $LEAN, if set: the lean to run. Exits 1 on any difference.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2; KERNELS=$3; SEED=${4:-1}
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src"
python3 -I "$HERE/lines.py" gen "$SEED" "$WORK"
printf 'pub mod Lines\n' > "$WORK/src/Lib.antt"
python3 -I - "$PROJECT" "$WORK" <<'PY'
import json, os, sys
project, work = sys.argv[1], sys.argv[2]
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaMirror", "mounts": mounts, "native-extensions": spec["native-extensions"]},
          open(os.path.join(work, "antt-project.json"), "w"), indent=2)
PY
(cd "$WORK" && "$ANTT" nf --step-limit 400000000 --whole src/Lines.antt all) > "$WORK/antt.out" 2> "$WORK/antt.err" ||
  { echo "antt nf failed:"; head -40 "$WORK/antt.err" "$WORK/antt.out"; exit 1; }
(cd "$WORK" && LEAN_PATH="$LEAN_LIB:$KERNELS" "${LEAN:-lean}" --run Lines.lean) > "$WORK/lean.out" 2> "$WORK/lean.err" ||
  { echo "lean --run Lines.lean failed:"; head -40 "$WORK/lean.err" "$WORK/lean.out"; exit 1; }
python3 -I "$HERE/lines.py" compare "$WORK/antt.out" "$WORK/lean.out"

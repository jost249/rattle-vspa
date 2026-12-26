#!/bin/bash
# The theorem of a program with kernels, applied to the program's real verdict (tests/lines/Applied.antt), and checked twice: by the compiler that gives the verdict, in the verdict's own project, and then, with the verdict and all below it, by `antt-core`, which has another kernel and no part of the compiler.
#   applied.sh PROGRAM RATTLE MESSAGE WORK
# PROGRAM is one that applied.py knows (`symbol`, `fir`, `dot`, `corr`, `taps`, `detect`, `ofdm`). RATTLE is as for tests/message/applied/applied.sh, with this `vspa-model` or a
# copy of it beside it, where Bazel builds the verdict. MESSAGE is the folder WORK that that script left: its copy of the compiler, which can check a module beside a
# verdict, and its `antt-core`. WORK is a new folder for the rest.
set -euo pipefail
PROGRAM=$1; RATTLE=$(cd "$2" && pwd); MESSAGE=$(cd "$3" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
MODEL=$(cd "$HERE/../../.." && pwd)
SITE=$(cd "$RATTLE/../vspa-model" && pwd)
[ ! -e "$4" ] || { echo "error: $4 exists" >&2; exit 1; }
[ -x "$MESSAGE/rattle" ] && [ -x "$MESSAGE/core/release/antt-core" ] || { echo "error: $MESSAGE is not what tests/message/applied/applied.sh leaves" >&2; exit 1; }
mkdir -p "$4"; WORK=$(cd "$4" && pwd)
name=${PROGRAM}_message its=rattle/${PROGRAM}_message
python3 -I "$HERE/applied.py" "$PROGRAM" crates > "$WORK/crates"
python3 -I "$HERE/applied.py" "$PROGRAM" module > "$WORK/Applied.antt"
python3 -I "$HERE/applied.py" "$PROGRAM" controls > "$WORK/controls"
fail() { echo "error: $1" >&2; exit 1; }
. "$HERE/../lock.sh"; lock_tree "$RATTLE"
# The verdict has these two folders from there, and the proof below has them from here.
for it in kernel_code/src antt/src; do diff -r "$SITE/$it" "$MODEL/$it" > "$WORK/diff" || { head -5 "$WORK/diff" >&2; fail "$it is another one beside $RATTLE"; }; done

echo "the verdict"
(cd "$SITE" && bazel build --@rattle//bazel:target=vspa2 //$its && bazel aquery --@rattle//bazel:target=vspa2 --output=text "mnemonic('.*', //$its)") > "$WORK/actions" 2> "$WORK/bazel.log" 9>&- ||
  { tail -5 "$WORK/bazel.log" >&2; fail "no verdict"; }
built=$(realpath "$SITE/bazel-bin")
main=${built%/bazel-out/*} bin=bazel-out/${built##*/bazel-out/}
cmp "$MESSAGE/copy/rattle/build/rattle" "$built/external/rattle+/rattle" || fail "the verdict is of another compiler than the copy in $MESSAGE"
mkdir "$WORK/run"; cd "$WORK/run"
mkdir -p "$bin/$its"
ln -s "$built/external" "$bin/external"
for it in "$built"/rattle/*; do [ "$(basename "$it")" = $name ] || ln -s "$it" "$bin/rattle/"; done
for it in "$built/$its/$name".crate.*; do ln -s "$it" "$bin/$its/"; done
ln -s "$main/external" "$main/antt" "$main/kernel_code" .
python3 -I - "$WORK/actions" "$bin/$its/$name.verdict" "$WORK/verdict.sh" <<'PY'
import sys
actions, verdict, out = sys.argv[1:4]
its = [a for a in open(actions).read().split("\naction ") if f"Outputs: [{verdict}," in a]
if len(its) != 1:
    sys.exit(f"error: {len(its)} actions write {verdict}")
line = its[0][its[0].index("Command Line: (exec ") + len("Command Line: (exec "):]
line = line[:line.index(")\n")]
open(out, "w").write('"$RATTLE_RUN" ' + line.split(" ", 1)[1] + "\n")
PY

mkdir "$WORK/beside"
# Each kernel's crate proves that the kernel's code keeps its contract, and a verdict doesn't quote a proof of a crate, so the module is checked here once more, with a name for each kernel.
while read -r crate module; do [ "$module" = - ] || sed "s/^mod Kept /mod $module /" "$SITE/rattle/$crate/proofs/Kept.antt" > "$WORK/beside/$module.antt"; done < "$WORK/crates"
while IFS== read -r library folder; do
  case $folder in rattle/*) echo "$library=$RATTLE/${folder#rattle/}/src" ;; *) echo "$library=$MODEL/$folder/src" ;; esac
done > "$WORK/beside/folders" <<'END'
RattleBehavior=rattle/compiler/backend/refinement/behavior
RattleInstances=rattle/compiler/backend/refinement/instances
RattleUsable=rattle/compiler/backend/abi/layout/usable
RattleTables=rattle/compiler/backend/abi/tables/model
RattleMirOptimizer=rattle/compiler/backend/passes/common/theory
RattleSpecializer=rattle/compiler/backend/passes/quick-specialize/theory
RattleBare=rattle/compiler/backend/refinement/bare
RattleLists=rattle/compiler/base/lists
VspaTame=./rattle/c_kernels/tame
VspaTranslation=translation
VspaVerdict=translation/verdict
END
check() {   # NAME [ANTT_BESIDE]
  rm -rf "${bin:?}/$its/$name.verdict" "${bin:?}/$its/$name.verdict.cache"
  RATTLE_RUN="$MESSAGE/rattle" ${2:+env ANTT_BESIDE="$2"} bash "$WORK/verdict.sh" > "$WORK/$1.log" 2>&1
}
check plain || { tail -5 "$WORK/plain.log" >&2; fail "the copy gives no verdict"; }
cmp "$bin/$its/$name.verdict" "$built/$its/$name.verdict" || fail "the copy gives another verdict"

echo "controls"
control() {   # NAME FROM TO TEXT: one thing changed in Applied.antt, and what the refusal has to say
  local from; from=$(printf '%s' "$2" | sed 's/[][\\.*^$/]/\\&/g')
  mkdir "$WORK/$1"; cp "$WORK/beside/folders" "$WORK"/beside/Kept*.antt "$WORK/$1/"
  sed "s/$from/$3/" "$WORK/Applied.antt" > "$WORK/$1/Applied.antt"
  ! cmp -s "$WORK/Applied.antt" "$WORK/$1/Applied.antt" || fail "the control $1 changes nothing"
  if check "$1" "$WORK/$1"; then fail "the control $1 passes"; fi
  grep -q "in \`Applied\`" "$WORK/$1.log" && grep -qF "$4" "$WORK/$1.log" || { cut -c1-300 "$WORK/$1.log" | tail -5 >&2; fail "the control $1 fails elsewhere"; }
}
[ "$(wc -l < "$WORK/controls")" = $((7 + $(grep -vc -- "-$" "$WORK/crates"))) ] || fail "there are not seven controls and one for each kernel"
while IFS=$'\t' read -r -u 3 name_of from to text; do control "$name_of" "$from" "$to" "$text"; done 3< "$WORK/controls"

echo "the theorem"
cp "$WORK/Applied.antt" "$WORK/beside/"
check beside "$WORK/beside" || { cut -c1-600 "$WORK/beside.log" | tail -5 >&2; fail "Applied.antt is refused"; }

echo "antt-core"
below=()
for it in external/rattle+/library/core/core external/rattle+/library/vspa_host/vspa_host rattle/kernel_words/kernel_words rattle/line_kernels/line_kernels \
    $(while read -r crate _; do echo "rattle/$crate/$crate"; done < "$WORK/crates") $its/$name.crate; do below+=("$bin/$it.contracts.cache" "$bin/$it.theorem.cache"); done
"$MESSAGE/core/release/antt-core" --kernel "${KERNEL:-proved}" --allow-native-ext nat,char,string --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem --hashes -j "${JOBS:-8}" \
  --show Applied.applied_meets --show Applied.applied_serves --show Applied.kept --show Applied.tame --show Applied.as_written --show Applied.applied_there --show Program.theorem "$(realpath "$bin/rattle/c_kernels/logic")" "${below[@]}" \
  "$bin/$its/$name.verdict.cache" > "$WORK/core.out" 2>&1 || { tail -3 "$WORK/core.out" | cut -c1-600 >&2; fail "antt-core refuses it"; }
[ "$(grep -c '^-- it rests on .*; axioms: none$' "$WORK/core.out")" = 7 ] || { grep '^-- it rests on' "$WORK/core.out" >&2; fail "an axiom is used"; }
grep '^-- it rests on' "$WORK/core.out" | sort -u
tail -1 "$WORK/core.out" | cut -c1-200
echo "applied_serves holds of the verdict of $its, with the kernels' code for the kernels"
python3 -I "$HERE/../premises.py" "$WORK/Applied.antt"

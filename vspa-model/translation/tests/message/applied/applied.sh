#!/bin/bash
# `verdict_main_meets`, applied to the real verdict of tests/target/message (Applied.antt), and checked twice: by the compiler that gives the verdict, in the
# verdict's own project, and then, with the verdict and all below it, by `antt-core`, which has another kernel and no part of the compiler.
#   applied.sh RATTLE WORK
# RATTLE is the folder `rattle` of a checkout with a bootstrapped build/ (rattle, stage2, stage5, cargo) and ../antt; Bazel builds the verdict there. WORK is a new
# folder for the rest: some 5 GB. It needs cargo, on the toolchain of the bootstrap, and takes about a quarter of an hour, nearly all of it for one link.
#
# The compiler has no way to check a module beside a verdict, so this gives a copy of it one (beside.patch, under 30 lines in antt-facade's check.rs), which reads
# ANTT_BESIDE. antt refuses what another build of it wrote and goes by the build id of the executable, so the copy gets the compiler's. Neither has to
# be trusted: with no ANTT_BESIDE the copy has to write the compiler's verdict, byte for byte, and `antt-core` reads the files that it left.
set -euo pipefail
RATTLE=$(cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
MODEL=$(cd "$HERE/../../../.." && pwd)
[ ! -e "$2" ] || { echo "error: $2 exists" >&2; exit 1; }
[ -x "$RATTLE/build/rattle" ] && [ -d "$RATTLE/../antt/lib/src" ] || { echo "error: $RATTLE is no folder \`rattle\` with a built compiler" >&2; exit 1; }
mkdir -p "$2"; WORK=$(cd "$2" && pwd)
its=tests/target/message
fail() { echo "error: $1" >&2; exit 1; }
. "$HERE/../../lock.sh"; lock_tree "$RATTLE"

echo "the verdict"
(cd "$RATTLE" && bazel build --//bazel:target=vspa2 //$its && bazel aquery --//bazel:target=vspa2 --output=text "mnemonic('.*', //$its)") > "$WORK/actions" 2> "$WORK/bazel.log" 9>&- ||
  { tail -5 "$WORK/bazel.log" >&2; fail "no verdict"; }
built=$(realpath "$RATTLE/bazel-bin")
main=${built%/bazel-out/*} bin=bazel-out/${built##*/bazel-out/}
mkdir "$WORK/run"; cd "$WORK/run"
mkdir -p "$bin/$its" "$bin/library"
ln -s "$main/$bin/bazel" "$bin/bazel"; ln -s "$main/$bin/library/core" "$main/$bin/library/vspa_host" "$bin/library/"
for it in rtb theorem; do ln -s "$main/$bin/$its/message.$it" "$bin/$its/"; done
ln -s "$RATTLE/logic" "$RATTLE/../antt" "$main/external" .
python3 -I - "$WORK/actions" "$bin/$its/message.verdict" "$WORK/verdict.sh" <<'PY'
import re, sys
actions, verdict, out = sys.argv[1:4]
its = [a for a in open(actions).read().split("\naction ") if f"Outputs: [{verdict}," in a]
if len(its) != 1:
    sys.exit(f"error: {len(its)} actions write {verdict}")
line = its[0][its[0].index("Command Line: (exec ") + len("Command Line: (exec "):]
line = line[:line.index(")\n")]
words = line.split(" ", 1)
open(out, "w").write('"$RATTLE_RUN" ' + words[1] + "\n")
PY

echo "the copy of the compiler"
mkdir -p "$WORK/copy/rattle/build"
cp -a "$RATTLE/../antt" "$WORK/copy/antt"
for it in bazel bootstrap compiler library; do cp -aL "$RATTLE/$it" "$WORK/copy/rattle/"; done
for it in stage2 stage5 cargo rattle; do cp -a "$RATTLE/build/$it" "$WORK/copy/rattle/build/"; done
cat > "$WORK/copy.sh" <<'END'
set -euo pipefail
patch -s -p1 < "$1"
source bootstrap/steps.sh
build_image
rm build/stage5/rattle
link build/rattle build/stage5 rattle --image "$image"
END
(cd "$WORK/copy/rattle" && exec bash "$WORK/copy.sh" "$HERE/beside.patch") > "$WORK/copy.log" 2>&1 || { tail -5 "$WORK/copy.log" >&2; fail "the copy doesn't build"; }
LC_ALL=C python3 -I - "$RATTLE/build/rattle" "$WORK/copy/rattle/build/stage5/rattle" "$WORK/rattle" <<'PY'
import re, subprocess, sys
own, new, out = sys.argv[1:4]
def build_id(path):
    return bytes.fromhex(re.search(r"BuildID\[sha1\]=([0-9a-f]{40})", subprocess.run(["file", "-L", path], capture_output=True, text=True).stdout)[1])
data = open(new, "rb").read()
if data.count(build_id(new)) != 1:
    sys.exit("error: the build id is not in the copy once")
open(out, "wb").write(data.replace(build_id(new), build_id(own)))
PY
chmod +x "$WORK/rattle"

mkdir "$WORK/beside"
while IFS== read -r name folder; do
  case $folder in rattle/*) echo "$name=$RATTLE/${folder#rattle/}/src" ;; *) echo "$name=$MODEL/$folder/src" ;; esac
done > "$WORK/beside/folders" <<'END'
RattleBehavior=rattle/compiler/backend/refinement/behavior
RattleInstances=rattle/compiler/backend/refinement/instances
RattleUsable=rattle/compiler/backend/abi/layout/usable
RattleTables=rattle/compiler/backend/abi/tables/model
RattleMirOptimizer=rattle/compiler/backend/passes/common/theory
RattleSpecializer=rattle/compiler/backend/passes/quick-specialize/theory
RattleBare=rattle/compiler/backend/refinement/bare
RattleLists=rattle/compiler/base/lists
VspaCode=kernel_code
vspa=antt
VspaTranslation=translation
VspaVerdict=translation/verdict
END
check() {   # NAME [ANTT_BESIDE]
  rm -rf "${bin:?}/$its/message.verdict" "${bin:?}/$its/message.verdict.cache"
  RATTLE_RUN="$WORK/rattle" ${2:+env ANTT_BESIDE="$2"} bash "$WORK/verdict.sh" > "$WORK/$1.log" 2>&1
}
check plain || { cat "$WORK/plain.log" >&2; fail "the copy gives no verdict"; }
cmp "$bin/$its/message.verdict" "$main/$bin/$its/message.verdict" || fail "the copy gives another verdict"

echo "controls"
control() {   # NAME FROM TO TEXT
  mkdir "$WORK/$1"; cp "$WORK/beside/folders" "$WORK/$1/"
  sed "s/$2/$3/" "$HERE/Applied.antt" > "$WORK/$1/Applied.antt"
  ! cmp -s "$HERE/Applied.antt" "$WORK/$1/Applied.antt" || fail "the control $1 changes nothing"
  if check "$1" "$WORK/$1"; then fail "the control $1 passes"; fi
  grep -q "in \`Applied\`" "$WORK/$1.log" && grep -qF "$4" "$WORK/$1.log" || { cut -c1-300 "$WORK/$1.log" >&2; fail "the control $1 fails elsewhere"; }
}
control depth 'max_type_depth = 128' 'max_type_depth = 127' '`127`'
control crates 'message.code ∷ vspa_host.code' 'vspa_host.code ∷ message.code' 'AreSpecialized'
control run_id 'written.functions run_id' 'written.functions 3' '(written.functions 3) ≡ true'
control written 'main_id tt) written.functions' 'main_id tt) (λ _. none)' 'none ≡ (loaded bare_loader written main_id'
control table '(reads_nothing words its)' '(λ _. none)' 'ImageHas words 4096 12416 (quiet words its) (λ x. none)'
control code 'subst Serves' 'subst InOrder' 'InOrder'

echo "the theorem"
cp "$HERE/Applied.antt" "$WORK/beside/"
check beside "$WORK/beside" || { cut -c1-600 "$WORK/beside.log" >&2; fail "Applied.antt is refused"; }

echo "antt-core"
(cd "$WORK/copy/antt" && CARGO_TARGET_DIR="$WORK/core" cargo build --release --locked -p antt-core) > "$WORK/core.log" 2>&1 || { tail -5 "$WORK/core.log" >&2; fail "antt-core doesn't build"; }
# The logic declares the two axioms, and the lines after each theorem say which it rests on.
"$WORK/core/release/antt-core" --kernel "${KERNEL:-proved}" --allow-native-ext nat,char,string --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem --hashes -j "${JOBS:-8}" \
  --show Applied.applied_meets --show Applied.applied_serves --show Applied.as_written --show Applied.applied_there --show Program.theorem "$(realpath "$bin/bazel/checked_linux_logic")" \
  "$bin"/library/core/core.{contracts,theorem}.cache "$bin"/library/vspa_host/vspa_host.{contracts,theorem}.cache "$main/$bin/$its/message.theorem.cache" \
  "$bin/$its/message.verdict.cache" > "$WORK/core.out" 2>&1 || { tail -3 "$WORK/core.out" | cut -c1-600 >&2; fail "antt-core refuses it"; }
[ "$(grep -c '^-- it rests on .*; axioms: none$' "$WORK/core.out")" = 5 ] || { grep '^-- it rests on' "$WORK/core.out" >&2; fail "an axiom is used"; }
grep '^-- it rests on' "$WORK/core.out"
tail -1 "$WORK/core.out" | cut -c1-200
echo "verdict_main_meets holds of the verdict of $its"
python3 -I "$HERE/../../premises.py" "$HERE/Applied.antt"

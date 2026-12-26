#!/usr/bin/env bash
# The checked-in MIR fixtures (tests/translation/mir) against the milestone sources.
#
#   regen-mir.sh --sources   compare the hashes in PROVENANCE with the tree (no antt, seconds)
#   regen-mir.sh             run the front end anew and diff its MIR with the fixtures
#   regen-mir.sh --update    the same, then replace the fixtures and PROVENANCE
#
# The last two need ANTT (the built antt) and take about 25 minutes with JOBS=12 and 4 GB of
# memory for the largest process. WORK is a folder for the runs that must not exist yet (default:
# a temporary one): stage 0 reuses the steps it finds, so an old folder could hold old MIR.
# Exit: 0 equal (or updated), 1 different, 2 cannot run.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
model=$(cd "$here/../.." && pwd)
rattle=$(cd "$model/../rattle" && pwd)
fixtures=$here/mir
# The milestones without foreign calls that need nothing but their folder: `milestone_NAME` → `NAME`.
plain="enums structs enum_refs arrays narrow bytes buffers lists helpers"
# One that calls a kernel but has no verdict: a test of the backend alone, and its folder says so (`axioms-unchecked`).
unchecked="lines"
mode=${1:---diff}
case $mode in --sources | --diff | --update) ;; *) sed -n '4,6p' "$0" >&2; exit 2 ;; esac

# hash NAME FOLDER PATTERN...: one hash over the contents and relative names of the matching files.
hash() {
  local name=$1 folder=$2 args=()
  shift 2
  for p; do args+=(-o -name "$p"); done
  printf 'source %s %s\n' "$name" "$(cd "$folder" && find . -type f \( "${args[@]:1}" \) -print0 |
    sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)"
}
sources() {
  hash milestone_kernels "$model/rattle/milestone_kernels" main.rt crates
  hash vspa_kernels "$model/rattle/vspa_kernels/src" lib.rt
  hash crc_message "$model/rattle/crc_message" lib.rt main.rt crates
  local m
  for m in $plain $unchecked; do hash "milestone_$m" "$model/rattle/milestone_$m" '*.rt' crates; done
  hash rattle/library/core "$rattle/library/core" '*.rt'
  hash rattle/reference "$rattle/reference" '*.antt' '*.sh' imports
  hash rattle/bootstrap/vspa "$rattle/bootstrap/vspa" vspa-mir.sh check-axioms.sh without-contracts.sh
}

if [ "$mode" = --sources ]; then
  if diff <(grep '^source ' "$fixtures/PROVENANCE") <(sources); then
    echo "MIR fixtures: the sources are those of PROVENANCE"; exit 0
  fi
  echo "error: the MIR fixtures are of other sources; run regen-mir.sh (--update)" >&2; exit 1
fi

: "${ANTT:?the built antt}"
export ANTT
if [ -n "${WORK:-}" ]; then
  [ ! -e "$WORK" ] || { echo "error: $WORK exists; stage 0 would reuse its steps" >&2; exit 2; }
  mkdir -p "$WORK"; work=$(cd "$WORK" && pwd)
else
  work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
fi
unset WORK
# The milestones are copied, so that nothing in the tree is written. `kernels.rt` is made anew from
# the proved source; the one in the tree is not tracked and may be old.
mkdir -p "$work/src"
for m in kernels $plain $unchecked; do
  cp -r "$model/rattle/milestone_$m" "$work/src/"
  sed "s|^core .*|core $rattle/library/core/src/lib.rt|" "$model/rattle/milestone_$m/crates" > "$work/src/milestone_$m/crates"
done
"$rattle/bootstrap/vspa/without-contracts.sh" "$model/rattle/vspa_kernels/src/lib.rt" \
  rev10 sum_lo2_indexed bitrev copy_half copy_word copy_lines > "$work/src/milestone_kernels/kernels.rt"
cp -r "$model/rattle/crc_message/program" "$work/src/crc_message"
sed "s|^core .*|core $rattle/library/core/src/lib.rt|" "$model/rattle/crc_message/program/crates" > "$work/src/crc_message/crates"
"$rattle/bootstrap/vspa/without-contracts.sh" "$model/rattle/crc_message/src/lib.rt" crc_step crc32 > "$work/src/crc_message/kernels.rt"
one() { # MILESTONE FIXTURE [AXIOMS]
  ( cd "$work/src/$1" && FRONT_END_ONLY=1 TARGET=vspa2 JOBS=${JOBS:-6} WORK=$work/$1 \
      "$rattle/reference/stage0/stage0.sh" --unproved crates "$work/$1.out" ) > "$work/$1.log" 2>&1 &&
    "$rattle/bootstrap/vspa/vspa-mir.sh" "$work/$1" "$work/mir/$2" ${3:+"$3"} >> "$work/$1.log" 2>&1 ||
    { tail -20 "$work/$1.log" >&2; echo "error: no MIR of $1" >&2; exit 2; }
}
mkdir -p "$work/mir"
one milestone_kernels kernels
one crc_message crc
for m in $plain; do one "milestone_$m" "$m"; done
for m in $unchecked; do AXIOMS_UNCHECKED=1 one "milestone_$m" "$m"; done
{ echo "# Written by tests/translation/regen-mir.sh; do not edit."
  "$ANTT" --version | head -1
  echo "target vspa2"
  sources; } > "$work/mir/PROVENANCE"

if [ "$mode" = --update ]; then
  for m in kernels crc $plain $unchecked; do rm -rf "${fixtures:?}/$m"; cp -r "$work/mir/$m" "$fixtures/"; done
  cp "$work/mir/PROVENANCE" "$fixtures/"
  echo "MIR fixtures: written"; exit 0
fi
# The antt line may differ (another build that prints the same MIR); the sources may not.
same=1; : > "$work/diff"
for m in kernels crc $plain $unchecked; do diff -r "$work/mir/$m" "$fixtures/$m" >> "$work/diff" 2>&1 || same=0; done
if [ $same = 1 ] && diff <(grep '^source ' "$fixtures/PROVENANCE") <(sources) >> "$work/diff"; then
  echo "MIR fixtures: equal to a fresh front-end run"
else
  cut -c1-200 "$work/diff" | head -40
  echo "error: the MIR fixtures differ from a fresh front-end run (--update replaces them)" >&2; exit 1
fi

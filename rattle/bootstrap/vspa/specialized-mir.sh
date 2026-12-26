#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# specialized-mir.sh TOOL TARGET SOURCES OUTPUT [program|specialized|written [NAME=FOLDER]..]: writes the MIR of the functions that a
# program's `main` calls, as the specializer leaves them, as a folder like vspa-mir.sh's.
# Its text is unproved, but read back: see compiler/cli/dump/README.md.
#
# TOOL is the executable of compiler/cli/dump, TARGET is x86_64 or vspa2, and SOURCES is a folder
# with main.rt, which becomes the crate `app` above `core`, `std` and `vspa_host`. OUTPUT must not exist yet.
# With `program`, `main` is the root, and is written too. With `written`, the functions are as the
# front end wrote them. If the MIR calls C functions, AXIOMS has to be the `.axioms` file of the
# program's verdict, or AXIOMS_UNCHECKED=1 for a test of the backend alone.
# Each NAME=FOLDER is one more crate that `app` names, with its lib.rt. It may use `core` and those named before it.
# OUTPUT/crates names `app` and these crates: the proofs that a reader is told of have to cover them all, as code of theirs can be in any function.

set -euo pipefail
shopt -s inherit_errexit
tool=$(realpath "$1") target=$2 sources=$(realpath "$3") output=$(realpath -m "$4") which=${5:-specialized}
axioms=${AXIOMS:+$(realpath "$AXIOMS")}
added=()
for it in "${@:6}"; do
  [[ $it == ?*=?* && -f ${it#*=}/lib.rt ]] || { echo "error: expected NAME=FOLDER, with a lib.rt in it: $it" >&2; exit 1; }
  added+=("${it%%=*}=$(realpath "${it#*=}")")
done
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source bootstrap/steps.sh

words=() folders=() names=()
for crate in $(crates library/std) library/vspa_host; do
  words+=("$(name "$crate")=$(root "$crate")$(for below in $(dependencies "$crate"); do printf ,%s "$(name "$below")"; done)")
  folders+=("$(dirname "$(root "$crate")")")
  names+=("$(name "$crate")")
done
above=() renames=(--transform "s|^$sources/|app/src/|")
for it in "${added[@]}"; do
  [[ " app ${names[*]} ${above[*]} " != *" ${it%%=*} "* ]] || { echo "error: two crates have the name ${it%%=*}" >&2; exit 1; }
  words+=("${it%%=*}=${it%%=*}/src/lib.rt,core$(printf %s "${above[@]/#/,}")")
  above+=("${it%%=*}")
  renames+=(--transform "s|^${it#*=}/|${it%%=*}/src/|")
done
{
  find "${folders[@]}" -name '*.rt' -printf '%p\0'
  find "$sources" "${added[@]#*=}" -name '*.rt' -printf '%p\0'
} | sort -z | tar c --format=ustar --dereference --hard-dereference --absolute-names "${renames[@]}" --null -T - |
  "$tool" "$target" "$which" "$output" "$(IFS=,; echo "${names[*]}")" "${words[@]}" "app=app/src/main.rt,core,std,vspa_host$(printf %s "${above[@]/#/,}")"
printf '%s\n' app "${above[@]}" > "$output/crates"

# The C functions against the axioms of the verdict, as vspa-mir.sh does it.
if [ -s "$output/foreign" ]; then
  if [ -n "$axioms" ]; then
    bootstrap/vspa/check-axioms.sh "$output/foreign" "$axioms"
  elif [ "${AXIOMS_UNCHECKED:-}" = 1 ]; then
    echo "warning: foreign calls not checked against a verdict's axioms (AXIOMS_UNCHECKED=1)" >&2
    : > "$output/axioms-unchecked"
  else
    echo "error: the MIR calls foreign functions; set AXIOMS to the verdict's .axioms file (or AXIOMS_UNCHECKED=1)" >&2
    exit 1
  fi
fi

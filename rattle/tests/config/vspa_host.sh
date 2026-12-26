#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# `vspa_host` declares system calls that only `vspa2` has. Its name and `--library-crates` let it, and nothing else.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
library=$(realpath -s "$(dirname "$0")")/../../library
core=$library/core/src/lib.rt host=$library/vspa_host/src/lib.rt
mkdir -p "$1"
cd "$1"

echo 'fn main() -> u8 { 0 }' > plain.rt
cat > answers.rt << 'END'
#![targets("x86_64-linux", "vspa2")]
fn main() -> u8 {
    let mut message = [0; 32];
    vspa_host::message::complete(1, 1, 0, &mut message);
    0
}
END

# build LIBRARY_CRATES NAME ROOT, where NAME is what `vspa_host` is called.
build() {
    "$rattle" build --unproved --crate-name app --library-crates "$1" --output app \
        "core=$core" "$2=$host,core" "app=$3,core,$2" 2> errors
}

refused() { # TEXT BUILD_ARGUMENT...
    if build "${@:2}"; then echo "this should be refused: ${*:2}"; exit 1; fi
    grep -qF -- "$1" errors || { cat errors; exit 1; }
}

# The same program without a call is fine, so what follows is about the calls and the names.
build core,vspa_host vspa_host plain.rt

# Linux has no such call.
refused 'refers to Runtime(SystemCall(' core,vspa_host vspa_host answers.rt
# Another crate can't declare them, even if it is listed.
refused 'can declare this' core,other other plain.rt
# Nor can this one, if it isn't.
refused 'only a crate in `--library-crates` can have this name' core vspa_host plain.rt

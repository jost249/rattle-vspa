#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# same_target.sh: checks that this library's target is the one that the crate `layout` computes
# layouts for. The two can't share a definition: the crate is about code, and this is a program's
# theorem. Then a control: with one number changed, the check has to fail. Set ANTT to antt's path.
#
# The crate's `Word` is a generated type, so this declares it again, for its two names.
set -euo pipefail
rattle=$(realpath "$(dirname "${BASH_SOURCE[0]}")/../../../..") antt=${ANTT:-antt}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mkdir -p "$work"/{crates/layout/specs,src}
cp "$rattle/compiler/backend/abi/layout/specs/Word.antt" "$work/crates/layout/specs/Word.antt"
echo 'pub mod layout' > "$work/crates/Lib.antt"
printf 'pub mod specs\npub mod types\n' > "$work/crates/layout.antt"
echo 'pub mod Word' > "$work/crates/layout/specs.antt"
cat > "$work/crates/layout/types.antt" <<'END'
pub data word-Word : Type 0 where
  Bits32 Bits64 : word-Word
END
cat > "$work/crates/antt-project.json" <<END
{
  "name": "Rattle",
  "src": ".",
  "mounts": {
    "RattleLanguage": "$rattle/logic/semantics/language",
    "native": "$rattle/../antt/lib/native",
    "std": "$rattle/../antt/lib"
  },
  "native-extensions": ["nat", "char", "string"]
}
END
echo 'pub mod Same' > "$work/src/Lib.antt"
cat > "$work/src/Same.antt" <<'END'
from Rattle.layout.specs.Word use vspa2 as of_layouts
from RattleVspaHost.Target use vspa2
from std.Path use refl, ◌≡◌

pub same_target : vspa2 ≡ of_layouts
same_target = refl
END
sed -e 's|"RattleVspaHost"|"SameTarget"|' -e "s|\"\.\./\.\./|\"$rattle/logic/|; s|\"$rattle/logic/\.\./|\"$rattle/|" \
  -e "s|\"mounts\": {|&\n    \"Rattle\": \"$work/crates\",\n    \"RattleVspaHost\": \"$rattle/logic/vspa/host\",|" \
  "$rattle/logic/vspa/host/antt-project.json" > "$work/antt-project.json"

"$antt" check "$work/src/Same.antt"
sed -i 's/max_atomic_size = 4/max_atomic_size = 8/' "$work/crates/layout/specs/Word.antt"
if "$antt" check "$work/src/Same.antt" > "$work/log" 2>&1; then
  echo "error: a different target passes" >&2; exit 1
fi
grep -q 'same_target' "$work/log" || { cat "$work/log" >&2; echo "error: the control fails for another reason" >&2; exit 1; }
echo "the targets are the same, and a different one is refused"

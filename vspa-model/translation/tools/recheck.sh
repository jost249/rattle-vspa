#!/bin/bash
# Re-checks the AnTT translation proof from nothing (docs/TRANSLATION.md):
#   ANTT=/path/to/antt tools/recheck.sh                 # copies, proofs, axioms
#   ANTT=… LEAN_LIB=…/.lake/build/lib/lean [LEAN=…/bin/lean] tools/recheck.sh   # and the mirror test
#   (LEAN_LIB: a vspa-model tree you control, built with `lake build VspaModel.Backend.LoadMir VspaModel.Backend.ExecU VspaModel.Pack.SourceTwin`;
#   LEAN defaults to the lean of ../lean-toolchain under $ELAN_HOME or ~/.elan, no PATH needed)
#   (with LEAN_LIB also the agreement of `translate` with FromRattle, on tests/agree/fixtures or
#   on MIR_DIRS="dir1 dir2")
#   LINE_KERNELS=…: the compiled modules of ../kernels (`make -C ../kernels/cmul_conj prove` and so on, for every kernel in tests/mirror/lines.py), one folder or several with `:` between them, for the mirror test of the kernels over lines
#   VERDICT_RATTLE=…/rattle …: also applies the theorems of the message program and of the line programs to their verdicts (tests/message/applied/applied.sh, tests/lines/applied.sh,
#   which say what that folder needs; 20 minutes, and 7 GB under $TMPDIR). Without it that step is NOT RUN, and the last line says so
#   JOBS=8 …: so many cores of theorems at once (default 4)
# In a copy of the tree this folder isn't enough: the steps also read ../tests, ../kernel_code, ../antt, ../docs, ../../rattle, ../../antt/lib and the Lean
# sources of ../VspaModel (tests/lines/statement.sh reads Pack/SourceTwin.lean).
# Exits non-zero on drift of the copied files, a kernel footprint that is not its extern's `&mut`, a refused declaration, an axiom, or a mirror
# difference, or a function that `translate` and FromRattle translate differently. Uses a fresh, temporary antt cache, so nothing is taken on trust from a cache.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ANTT:?set ANTT to the antt binary}"
CACHE=$(mktemp -d)
trap 'rc=$?; [ $rc = 0 ] || echo "recheck.sh: FAILED (rc $rc) in the step above"; rm -rf "$CACHE"' EXIT
export ANTT_CACHE_DIR=$CACHE

# This project mounts the repo's own antt/lib; the rattle/ libraries it imports mount it through
# the tracked symlinks rattle/antt/lib -> ../../antt/lib (and port). A copy that drops symlinks
# (e.g. an extraction without them) breaks those, not this project: say so plainly.
if [ ! -f ../../antt/lib/native/antt-project.json ]; then
  echo "missing ../../antt/lib (the repo's AnTT library)"; exit 2
fi
if [ ! -f ../../rattle/antt/lib/native/antt-project.json ]; then
  echo "rattle/antt/lib is missing: in git it is a symlink to ../../antt/lib that this copy lost;"
  echo "restore it (git checkout -- rattle/antt, or ln -s ../../antt/lib rattle/antt/lib)"; exit 2
fi

echo "== copied files (tools/copies.json)"
python3 tools/check_copies.py

echo "== the words of the kernels against the formulas in their crates (tools/fft_words.py, tests/lines/formulas.sh)"
python3 -I tools/fft_words.py --check
tests/lines/formulas.sh "$ANTT"

echo "== proofs: antt check --no-cache src"
checked() {   # LOG: a check of `src` in this directory, with what was refused
  local rc=0
  "$ANTT" check --no-cache src > "$1" 2>&1 || rc=$?
  if [ $rc = 0 ]; then grep "admitted" "$1" | tail -1; else
    echo "antt check ends with $rc:"
    grep -E '^src/[^:]*:[0-9]+:[0-9]+: ' "$1" | grep -v ' warning: \| note: ' | cut -c1-400 | head -20
    tail -1 "$1" | cut -c1-400
    return 1
  fi
}
checked "$CACHE/check.log"

axioms() {   # FILE NAME
  local core="$CACHE/$(basename "$1" .antt).$2.core" err="$CACHE/$(basename "$1" .antt).$2.err" rc=0
  "$ANTT" print --standalone "$1" "$2" 2> "$err" > "$core" || rc=$?
  if [ $rc != 0 ]; then
    echo "no core of \`$2\` ($1), antt ends with $rc:"
    grep -v 'warning:\|note:' "$err" | cut -c1-400 | tail -8
    return 1
  fi
  python3 - "$2" "$core" <<'PY' || rc=$?
import re, sys
declared, defined = set(), set()
for line in open(sys.argv[2]):
    m = re.match(r'^(sealed )?"([^"]+)" (:|=)', line)
    if m:
        (declared if m.group(3) == ":" and not m.group(1) else defined).add(m.group(2))
loose = sorted(declared - defined)
print(f"{sys.argv[1]}: {len(defined)} definitions in its standalone core, axioms: {loose or 'none'}")
sys.exit(1 if loose else 0)
PY
  rm -f "$core" "$err"
  return $rc
}

echo "== axioms of the theorems (antt print --standalone)"
axioms_of() {   # NAME: a theorem of src, or MODULE.NAME
  local name=$1 file
  file=src/Instances.antt
  case "$name" in
    *.*) file=src/${name%.*}.antt name=${name##*.} ;;
    translation_*|function_sound|tag_sound) file=src/Sound.antt ;;
    split_denotes|as_denotes|split_body_runs|apart_runs|named_body|iterate_mapped|runs_same) file=src/SplitSound.antt ;;
    as_split) file=src/Sound.antt ;;
    not_stuck|not_stuck_in|not_stuck_any|catches) file=src/NotStuck.antt ;;
    settles) file=src/Settles.antt ;;
    main_reaches) file=src/MainRuns.antt ;;
    message_answers|message_never_stuck) file=src/MainTwin.antt ;;
    main_twin|main_never_stuck|loud_there|quiet_there) file=src/TwinMain.antt ;;
    cut_same|cut_image|words_twin) file=src/WordRoutine.antt ;;
    deep_layout|row_shape) file=src/Deep.antt ;;
    rooms_arranged) file=src/SolidRooms.antt ;;
    context_trees|context_whole|context_whole_trees|tree_layout) file=src/TreeTypes.antt ;;
    chain_acts) file=src/DeepPlaces.antt ;;
    load_inner|store_inner|keeps_value) file=src/InnerStructs.antt ;;
    plan_room) file=src/PlanRooms.antt ;;
    room_in) file=src/MixedPlaces.antt ;;
    spread_laid) file=src/SpreadLayout.antt ;;
    load_spread|store_spread) file=src/SpreadRefs.antt ;;
    load_tree|store_tree) file=src/TreeSlots.antt ;;
    tree_laid_top) file=src/TreeTops.antt ;;
    choice_in) file=src/Choices.antt ;;
    field_tag_step) file=src/TreeTags.antt ;;
    static_step|statics_kept|statics_added|static_found) file=src/StaticSpots.antt ;;
    table_is|table_says) file=src/Tables.antt ;;
    table_loaded|loaded_at|table_kept) file=src/Loaded.antt ;;
    table_there|table_mirrored|table_left) file=src/TablesStay.antt ;;
    still_fit) file=src/Lasting.antt ;;
    table_lasts|table_at) file=src/TablesHold.antt ;;
    stored_writable) file=src/Stores.antt ;;
    choice_value) file=src/TreeSteps.antt ;;
    tree_contents) file=src/Relation.antt ;;
    chain_spot_acts) file=src/Spots.antt ;;
    address_chain) file=src/Steps.antt ;;
    outer_found|mixed_found|outer_lies|mixed_lies) file=src/NestedTypes.antt ;;
    main_answers|returns_so) file=src/MainReturn.antt ;;
    its_end) file=src/MainRuns.antt ;;
    some_result|some_result_any) file=src/Total.antt ;;
    panicked) file=src/Panicked.antt ;;
    panics_too|panics_at_last) file=src/WholeRun.antt ;;
    always_place|never_overflows) file=src/Bounded.antt ;;
    functions_good|start_never_faults) file=src/Calm.antt ;;
    message_never_faults) file=src/MessageRoom.antt ;;
    never_faults_on|halts_later|entered) file=src/Reached.antt ;;
    is_message|answer_never_stuck|answers) file=src/MessageAnswers.antt ;;
    enough) file=src/Fuel.antt ;;
    never_ends) file=src/Endless.antt ;;
    message_run_*) file=src/Message.antt ;;
    empty_slot) file=src/StructSlots.antt ;;
    kernels_hunted|permits) file=src/KernelHunts.antt ;;
    muls_i32|muls_i32_never|shl_i32|shlw_i32|shrw_i32) file=src/SignedOps.antt ;;
    overflow_panics|cast_panics|neg_panics|index_panics) file=src/OverflowPanics.antt ;;
    small_panics|range_panics|copies_have_values|small_neg_panics) file=src/SmallPanics.antt ;;
    run_storage_at) file=src/Forward.antt ;;
    answered) file=src/KernelAnswers.antt ;;
    catches_u) file=src/HuntU.antt ;;
    u_told|u_result) file=src/ExecU.antt ;;
    not_stuck_u) file=src/NotStuckU.antt ;;
    sum_lo2_sem|bitrev_sem|copy_sem|reads_from) file=src/KernelReads.antt ;;
    good_u|bad_told|bad_u|bad_u_all) file=src/CalleeArrays.antt ;;
    mirror_wiped) file=src/Wiped.antt ;;
    own_within) file=src/Own.antt ;;
    copy_gives|bitrev_gives|sum_lo2_gives) file=src/KernelEnds.antt ;;
    *_never_stuck) file=src/NotStuckRuns.antt ;;
    told_exec) file=src/Told.antt ;;
    no_way) file=src/Walk.antt ;;
    fn_sound|shape_sound) file=src/Sound.antt ;;
    erased_run|array_word|finished) file=src/Marks.antt ;;
    owns_own|owns_nothing) file=src/Own.antt ;;
    enters_grown|spans_grown) file=src/Touches.antt ;;
    exec_guarded) file=src/Twin.antt ;;
    bare_ok|neg_ok) file=src/BareOps.antt ;;
    plain_takes|cast_tested) file=src/Casts.antt ;;
    guard_append) file=src/Spots.antt ;;
    operator_grows|sign_grows) file=src/Grows.antt ;;
    bare_*) file=src/BareKernels.antt ;;
    exec_leaves|array_result|layout_own|struct_value|tag_value) file=src/Results.antt ;;
    get_line_translates) file=src/GetLine.antt ;;
    fitting|rel_wide|assigns_run|built_step|moved_step|stored_result) file=src/Structs.antt ;;
    make_pair_translates|swap2_translates|tagged_translates) file=src/Pairs.antt ;;
    laid_out|context_structs) file=src/StructLayout.antt ;;
    stored) file=src/Relation.antt ;;
    assign_field|with_storage_step) file=src/Steps.antt ;;
    empty_slot|load_struct|store_struct) file=src/StructSlots.antt ;;
    loads_run|struct_call_step|tag_call_step) file=src/StructCalls.antt ;;
    out_run|bodies_at) file=src/Sound.antt ;;
    pair_use_translates|tagged_use_translates) file=src/PairUse.antt ;;
    entry_run|args_words|params_hold) file=src/Params.antt ;;
    wide_no_block) file=src/Alloc.antt ;;
    params_known|entry_params|entry_rel) file=src/Entry.antt ;;
    weigh_translates|weigh_use_translates|pick_tagged_translates|pick_use_translates) file=src/StructParams.antt ;;
    copy_lines_translates|drop_translates) file=src/CopyLines.antt ;;
    copy_lines_at_translates) file=src/CopyLinesAt.antt ;;
    tag_there) file=src/EnumTags.antt ;;
    context_enums) file=src/EnumLayout.antt ;;
    field_found) file=src/Operands.antt ;;
    match_found) file=src/Matches.antt ;;
    match_step) file=src/MatchStep.antt ;;
    enum_built|enum_moved|load_enum|store_enum|tag_word|tag_wide|tag_return_step) file=src/Enums.antt ;;
    checked_or_translates|opt_use_translates|shape_area_translates|mode_code_translates|checked_add_alone|half_if_even_alone|shape_of_alone|mode_of_alone) file=src/Options.antt ;;
    checked_add_*|checked_or_*|half_if_even_*|opt_use_*|shape_*|mode_*) file=src/OptionUse.antt ;;
    callees_*|caller_*) file=src/Callees.antt ;;
    plain_lines_*|parts_*) file=src/Extracts.antt ;;
    choose_*|plain_sound|plain_aborts|plain_translates) file=src/TreeUse.antt ;;
    word_is|inner_is|unpacked_at|tree_field_is|same_trees_eq) file=src/TreeValues.antt ;;
    tree_sources|tree_built|tree_moved|inner_moved) file=src/TreeSteps.antt ;;
    nth_field|value_field_is) file=src/Operands.antt ;;
    assign_extract|assign_variant|load_at|store_at|load_spot|store_spot|address_field) file=src/Steps.antt ;;
    arranged_same|tag_is) file=src/EnumPlaces.antt ;;
    tag_ref) file=src/Steps.antt ;;
    switch_step) file=src/Switches.antt ;;
    tune_*|weigh_shape_*) file=src/EnumRefs.antt ;;
    block_layout) file=src/FrameWords.antt ;;
    array_step) file=src/ArrayStep.antt ;;
    hold_*|swap_refs_*|word_refs_*) file=src/FrameRefs.antt ;;
    context_wholes) file=src/Wholes.antt ;;
    instance_room) file=src/StructLayout.antt ;;
    load_ref|store_ref) file=src/RefStructs.antt ;;
    load_grown|store_grown) file=src/GrownSteps.antt ;;
    context_grown) file=src/EnumWholes.antt ;;
    padding|mirror_less|write_modulo) file=src/RefEnums.antt ;;
    trade_*|swap_sound|swap_aborts|swap_translates) file=src/WholeRefs.antt ;;
    placed|placed_field) file=src/Offsets.antt ;;
    context_places) file=src/EnumPlaces.antt ;;
    field_acts|element_acts|further_acts|spot_acts) file=src/Spots.antt ;;
    turn_fields_*|swap_ends_*|slice_index_*|weigh_ref_*|bump_ref_*) file=src/FieldRefs.antt ;;
    const_found|enum_code_found) file=src/Grows.antt ;;
    drop_found) file=src/Drops.antt ;;
    context_witness|context_resolves) file=src/Resolve.antt ;;
    forgotten) file=src/Relation.antt ;;
    take_step|any_call|gone_flag|gone_closed) file=src/DropStep.antt ;;
    assign_further|assign_moved|assign_const) file=src/Steps.antt ;;
    count_any) file=src/Places.antt ;;
    row_within) file=src/Spots.antt ;;
    copy_k_lines) file=src/KernelWrites.antt ;;
    exec_unchecked) file=src/MirFacts.antt ;;
    held_lines|held_line|copy_clause|sum_lo2_clause) file=src/Decoded.antt ;;
    sum_lo2_pre_facts|copy_pre_facts) file=src/KernelPre.antt ;;
    nested_bytes) file=src/ChainStep.antt ;;
    fill_site_refused) file=src/FillSite.antt ;;
    site_pre_clean|temp_storage) file=src/SiteStep.antt ;;
    store_temp_val|load_temp_val|tail_chain_runs|site_three) file=src/ChainSite.antt ;;
    filling_runs|filling_store|filling_pair|filling_tail) file=src/Fillings.antt ;;
    small_store) file=src/SmallStore.antt ;;
    spread_small|small_runs) file=src/SmallFills.antt ;;
    small_array_layout) file=src/SmallArrays.antt ;;
    arrives) file=src/Arrives.antt ;;
    fir_arrives|header_arrives) file=src/NarrowReturns.antt ;;
    function_inks|good_in) file=src/Inked.antt ;;
    foreign_frame|called_returns|held_foreign) file=src/Footprint.antt ;;
    held_writes|held_entry) file=src/Held.antt ;;
    load_block|move_block|held_block|mirror_off) file=src/BlockStep.antt ;;
    store_block|encoded_fields|return_block) file=src/BlockStore.antt ;;
    entry_held) file=src/Entry.antt ;;
    keep_site_blocks) file=src/KeepSite.antt ;;
    swap_lines_blocks) file=src/SwapLines.antt ;;
    copy_fits) file=src/KernelFootprints.antt ;;
    line_gives|with_gives) file=src/LineKernelRuns.antt ;;
    line_fits|line_sem|line_words|with_fits|with_sem|with_words|corr32_proper|fir_any_proper|by_word_proper|cmul_conj_proper|cmul_conj_known|fir16_proper|fir16_known|dot_conj_proper|dot_conj_known|cmul_conj_sf_proper) file=src/LineKernels.antt ;;
    fft*_small) file=src/FftWords.antt ;;
    fft*_proper) file=src/FftKernels.antt ;;
    product_ends|product_translates) file=src/LineProduct.antt ;;
  esac
  axioms "$file" "$name"
}
export -f axioms axioms_of
export ANTT CACHE
THEOREMS="still_fit table_lasts table_at TwinTables.with_tables TwinTables.tables_known TwinTables.tables_left TwinTables.tested_have TwinTables.all_there TablesLaid.laid_has NextMessage.next_image TwinBlock.alike_with
    ConstantTaps.translated ConstantTaps.checks ConstantTaps.shows ConstantTaps.image_there ConstantTaps.starts_there ConstantTaps.placed_there ConstantTaps.spared_there static_step statics_kept statics_added static_found table_is table_says table_loaded loaded_at table_kept table_there table_mirrored table_left stored_writable plan_room room_in spread_laid load_spread store_spread load_tree store_tree tree_laid_top choice_in choice_value field_tag_step tree_contents keeps_value load_inner store_inner chain_acts chain_spot_acts address_chain row_shape deep_layout context_trees context_whole context_whole_trees rooms_arranged tree_layout outer_found mixed_found outer_lies mixed_lies cut_same cut_image words_twin main_reaches its_end returns_so main_answers main_twin main_never_stuck loud_there quiet_there message_answers message_never_stuck never_faults_on halts_later entered is_message answer_never_stuck answers settles always_place never_overflows functions_good start_never_faults message_never_faults some_result panicked panics_too panics_at_last message_run_ends enough never_ends not_stuck copy_word_never_stuck sum_lo2_never_stuck message_run_translates message_run_sound message_run_aborts message_run_never_stuck empty_slot catches told_exec no_way fn_sound enters_grown erased_run array_word finished owns_own owns_nothing fill_at_never_stuck pair_use_never_stuck make_pair_never_stuck not_stuck_in not_stuck_any kernels_hunted permits not_stuck_u catches_u u_told u_result mirror_wiped own_within sum_lo2_sem bitrev_sem copy_sem reads_from good_u bad_told bad_u bad_u_all answered run_storage_at overflow_panics cast_panics neg_panics index_panics small_panics range_panics copies_have_values small_neg_panics copy_gives bitrev_gives sum_lo2_gives muls_i32 muls_i32_never shl_i32 shlw_i32 shrw_i32 some_result_any shape_sound spans_grown translation_sound translation_aborts copy_half_sound copy_word_sound sum_lo2_sound line4_sound line32_sound
    fill_at_sound flip_sound from_bool_sound copy_half_aborts copy_word_aborts sum_lo2_aborts line4_aborts line32_aborts fill_at_aborts
    flip_aborts from_bool_aborts fill4_sound fill4_aborts copy4_sound copy4_aborts
    wrapping_mul_sound wrapping_mul_aborts checked_sum_sound checked_sum_aborts rev10_sound rev10_aborts signed_step_sound signed_step_aborts
    copy_k_lines exec_unchecked held_lines held_line copy_clause sum_lo2_clause sum_lo2_pre_facts copy_pre_facts fill_lines_sound fill_lines_aborts nested_bytes
    fill_site_sound fill_site_aborts fill_site_refused site_pre_clean temp_storage
    filling_runs filling_store filling_pair filling_tail small_store spread_small small_runs small_array_layout arrives fir_arrives header_arrives function_inks good_in
    store_temp_val load_temp_val tail_chain_runs site_three
    foreign_frame called_returns copy_fits line_gives with_gives line_fits line_sem line_words with_fits with_sem with_words by_word_proper corr32_proper fir_any_proper cmul_conj_proper cmul_conj_known fir16_proper fir16_known dot_conj_proper dot_conj_known cmul_conj_sf_proper fft16_small fft16_proper fft32_small fft32_proper fft64_small fft64_proper fft128_1_small fft128_1_proper fft128_2_small fft128_2_proper fft128_3_small fft128_3_proper KernelList.no_mir_there KernelList.code_there KernelList.has_code KernelList.writes_fit KernelList.each_kernel KernelList.both_each product_ends product_translates LineInks.line_inks LineInks.with_inks LineRoutines.line_works LineRoutines.with_works MainWalk.enters MainWalk.word_loaded MainWalk.sends MainWalk.rest_ends TwinBlock.alike MainBack.returns_so MainBack.sent_back LinesProgram.never_faults_here LinesProgram.is_lines LinesRuns.comes_to_call LinesRuns.its_end LinesCallee.callee_sound LinesCallee.callee_ends LinesReturn.callee_twin_ends LinesReturn.main_answers LinesTwin.main_twin LinesWords.cut_image LinesWords.words_twin ImagesThere.taken_name LinesTwin.main_never_stuck LinesTwin.quiet_there LinesTwin.loud_there FirMessage.translated FirMessage.checks FirMessage.shows SymbolMessage.translated SymbolMessage.checks SymbolMessage.shows held_foreign held_writes held_entry
    load_block move_block held_block mirror_off store_block encoded_fields entry_held keep_site_sound keep_site_aborts keep_site_blocks swap_lines_sound swap_lines_aborts swap_lines_blocks
    return_block exec_leaves array_result function_sound get_line_sound get_line_aborts get_line_translates
    rel_wide assigns_run built_step moved_step stored_result layout_own struct_value make_pair_sound make_pair_aborts make_pair_translates swap2_sound swap2_aborts swap2_translates tagged_translates
    laid_out context_structs stored assign_field with_storage_step empty_slot load_struct store_struct loads_run struct_call_step out_run bodies_at
    pair_use_sound pair_use_aborts pair_use_translates tagged_use_translates
    entry_run args_words params_hold wide_no_block params_known entry_params entry_rel
    weigh_use_sound pick_use_sound weigh_translates weigh_use_translates pick_tagged_translates pick_use_translates
    copy_lines_sound copy_lines_aborts copy_lines_translates drop_translates drop_found context_witness forgotten take_step any_call gone_flag gone_closed assign_further assign_moved count_any row_within
    copy_lines_at_sound copy_lines_at_aborts copy_lines_at_translates const_found assign_const context_resolves
    tag_there context_enums field_found match_found match_step enum_built enum_moved load_enum store_enum enum_code_found
    checked_add_sound checked_add_aborts half_if_even_sound half_if_even_aborts shape_of_sound shape_of_aborts checked_or_sound checked_or_aborts
    opt_use_sound opt_use_aborts shape_area_sound shape_area_aborts checked_add_alone half_if_even_alone shape_of_alone
    checked_or_translates opt_use_translates shape_area_translates
    tag_word tag_wide tag_return_step tag_call_step tag_value tag_sound callees_ok callees_need caller_sound caller_aborts
    mode_of_sound mode_of_aborts mode_code_sound mode_code_aborts mode_of_alone mode_code_translates
    nth_field value_field_is assign_extract plain_lines_sound plain_lines_aborts plain_lines_translates parts_sound parts_aborts parts_translates choose_sound choose_aborts choose_translates plain_sound plain_aborts plain_translates
    fitting word_is inner_is unpacked_at tree_field_is same_trees_eq tree_sources tree_built tree_moved inner_moved assign_variant
    placed placed_field context_places field_acts element_acts further_acts spot_acts load_at store_at load_spot store_spot address_field
    turn_fields_sound turn_fields_aborts turn_fields_translates swap_ends_sound swap_ends_aborts swap_ends_translates slice_index_sound slice_index_aborts slice_index_translates weigh_ref_sound weigh_ref_aborts weigh_ref_translates bump_ref_sound bump_ref_aborts bump_ref_translates
    context_grown padding mirror_less write_modulo load_grown store_grown
    context_wholes instance_room load_ref store_ref trade_sound trade_aborts trade_translates swap_sound swap_aborts swap_translates
    block_layout array_step hold_sound hold_aborts hold_translates swap_refs_sound swap_refs_aborts swap_refs_translates word_refs_sound word_refs_aborts word_refs_translates
    arranged_same tag_is tag_ref switch_step tune_sound tune_aborts tune_translates weigh_shape_sound weigh_shape_aborts weigh_shape_translates
    split_denotes as_denotes split_body_runs apart_runs named_body iterate_mapped runs_same as_split
    exec_guarded bare_ok neg_ok plain_takes cast_tested guard_append operator_grows sign_grows
    bare_copy_lines_sound bare_copy_lines_aborts bare_copy_lines_translates bare_sum_lo2_fixed_sound bare_sum_lo2_fixed_aborts bare_sum_lo2_fixed_translates bare_bitrev_sound bare_bitrev_aborts bare_bitrev_translates bare_to_three_sound bare_to_three_aborts bare_to_three_translates bare_minus_half_sound bare_minus_half_aborts bare_minus_half_translates"
# The first one fills the cache, the others share it: JOBS at a time.
axioms_of not_stuck
printf '%s\n' $THEOREMS | grep -vx not_stuck | xargs -P "${JOBS:-4}" -I{} bash -c 'axioms_of {}' ||
  { echo "a theorem has no core, or rests on an axiom (above)"; exit 1; }

echo "== from the verdict to the twin (verdict/)"
(cd verdict
 checked "$CACHE/verdict.log"
 axioms src/Verdict.antt starts_safe
 axioms src/Verdict.antt starts_ending
 axioms src/Message.antt verdict_never_stuck
 axioms src/Message.antt verdict_answers
 axioms src/Message.antt verdict_message_never_stuck
 axioms src/Message.antt verdict_message_answers
 axioms src/Message.antt verdict_main_twin
 axioms src/Message.antt verdict_main_never_stuck
 axioms src/Message.antt verdict_main_meets
 axioms src/Lines.antt verdict_lines_twin
 axioms src/Lines.antt verdict_lines_never_stuck
 axioms src/Lines.antt verdict_lines_meets
 axioms src/Lines.antt verdict_lines_gives
 axioms src/Contract.antt returns_meet)

echo "== the message program of src/MessageRoom.antt against the dumped MIR (tests/message)"
tests/message/run.sh "$ANTT"

if [ -n "${LEAN_LIB:-}" ]; then
  # The lean of vspa-model's own toolchain (../lean-toolchain), not whatever `lean` is on PATH: an
  # elan proxy run from a temporary directory would pick its default toolchain, which can't read
  # oleans built by another version.
  if [ -z "${LEAN:-}" ]; then
    toolchain=$(tr -d '[:space:]' < ../lean-toolchain)
    dir=$(printf '%s' "$toolchain" | sed 's#/#--#g; s#:#---#g')
    LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/$dir/bin/lean
  fi
  if [ ! -x "$LEAN" ]; then
    echo "no lean at $LEAN: set LEAN to the lean of $(cat ../lean-toolchain)"; exit 2
  fi
  export LEAN
  echo "== lean: $LEAN ($("$LEAN" --version | head -1)), LEAN_LIB=$LEAN_LIB"
  probe=$(mktemp -d)
  printf 'import VspaModel.Backend.LoadMir\nimport VspaModel.Backend.ExecU\nimport VspaModel.Backend.ForeignCall\ndef main : IO Unit := IO.println "lean-lib-ok"\n' > "$probe/Probe.lean"
  if ! out=$(cd "$probe" && LEAN_PATH="$LEAN_LIB" "$LEAN" --run Probe.lean 2>&1) || [ "$out" != lean-lib-ok ]; then
    echo "LEAN_LIB does not load with this lean (missing or stale oleans of VspaModel.Backend.LoadMir or ExecU,"
    echo "or built by another toolchain). lean said:"; printf '%s\n' "$out" | head -20
    rm -rf "$probe"; exit 2
  fi
  rm -rf "$probe"

  echo "== the program of src/TwinMain.antt against the driver's (tests/message)"
  tests/message/twin.sh "$ANTT" "$LEAN_LIB"

  echo "== the line programs src/{Fir,Symbol,Dot,Corr,Taps,Detect,Ofdm,Spectrum}Message.antt against their MIR and the driver's (tests/lines)"
  tests/lines/run.sh "$ANTT" "$LEAN_LIB"

  echo "== the seam for the line programs: AnTT's statement and Lean's are those that were read (tests/lines/statement.sh)"
  tests/lines/statement.sh "$ANTT" "$LEAN_LIB"

  echo "== mirror test of src/Mir.antt against Mir.lean"
  tests/mirror/run.sh "$ANTT" "$LEAN_LIB" 1 200 2>&1 | grep -v "note:"

  echo "== mirror test of the kernels over lines against LineKernel.lean (tests/mirror/lines.sh)"
  if [ -n "${LINE_KERNELS:-}" ]; then tests/mirror/lines.sh "$ANTT" "$LEAN_LIB" "$LINE_KERNELS"; else
    echo "NOT RUN: set LINE_KERNELS to a folder with the compiled modules of ../kernels"; fi
fi

if [ -n "${LEAN_LIB:-}" ]; then
  # FromRattle's `fuse` on by default (fused temporaries); FUSE=0 for the unfused check.
  export FUSE=${FUSE:-1}
  echo "== agreement of translate with FromRattle on dumped MIR (tests/agree/fixtures, or MIR_DIRS), FUSE=$FUSE"
  # shellcheck disable=SC2086
  tests/agree/run.sh "$ANTT" "$LEAN_LIB" ${MIR_DIRS:-}
fi

echo "== the theorems beside a semantics where a checked operator, cast or index aborts (tools/panicking.sh)"
tools/panicking.sh

echo "== the message program's theorem, applied to its verdict (tests/message/applied)"
if [ -n "${VERDICT_RATTLE:-}" ]; then
  env -u ANTT_CACHE_DIR tests/message/applied/applied.sh "$VERDICT_RATTLE" "$CACHE/applied"
  for it in symbol fir dot corr taps detect ofdm spectrum; do
    echo "== the theorem of the line programs, applied to the verdict of ${it}_message (tests/lines/applied.sh)"
    env -u ANTT_CACHE_DIR tests/lines/applied.sh $it "$VERDICT_RATTLE" "$CACHE/applied" "$CACHE/$it"
  done
  echo "recheck.sh: all steps passed"
else
  echo "NOT RUN: set VERDICT_RATTLE to a folder \`rattle\` with a built compiler"
  echo "recheck.sh: all other steps passed; the theorems applied to the verdicts of message, symbol, fir, dot, corr, taps, detect, ofdm and spectrum NOT RUN"
fi

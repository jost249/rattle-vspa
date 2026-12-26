import VspaModel.Pack.OwnFull
import VspaModel.Pack.OwnPremises
import VspaModel.Backend.TranslationCopyWord
import VspaModel.Backend.TranslationSumLo2
import VspaModel.Backend.TranslationSumLo2Ab
import VspaModel.Backend.KernelSteps
import VspaModel.Backend.ExecGFSound
import VspaModel.Backend.ExecU
import VspaModel.Backend.HomeOps
import VspaModel.Pack.ProgPanic
import VspaModel.Pack.Wake
import VspaModel.Pack.CompletePacked
import VspaModel.Pack.EntryKernels
import VspaModel.Pack.PanicReply
import VspaModel.Pack.AnswerLast
import VspaModel.Pack.MemOrder
import VspaModel.Pack.MemRun
import VspaModel.Pack.ProgMem
import VspaModel.Pack.SourceTwin
import VspaModel.Backend.CopyClause
import VspaModel.Backend.ClauseText
import VspaModel.Backend.KernelClauses
import VspaModel.Pack.ProgFull
import VspaModel.Pack.FullTotal
import VspaModel.Pack.BitsRun
import VspaModel.Pack.DirectProg
import VspaModel.Pack.FullWake
import VspaModel.Backend.CopybitsCall
import VspaModel.Backend.Order
import VspaModel.Backend.Walk
import VspaModel.Backend.Enter
import VspaModel.Backend.CondOps
import VspaModel.Backend.Rounds
import VspaModel.Backend.Bits
import VspaModel.Proofs.CopyBitsKernel
import VspaModel.Backend.TranslationKernels
#print axioms Vspa.Backend.Mir.toCtl_ok
#print axioms Vspa.Backend.Mir.Fn.code_eq
#print axioms Vspa.Backend.Mir.fn_call_soft_ok
#print axioms Vspa.Backend.Mir.copyHalf_call_ok
#print axioms Vspa.Backend.Mir.copyHalf_spec
#print axioms Vspa.Backend.Mir.stmts_ok
#print axioms Vspa.Backend.Mir.fn_soft_ok
#print axioms Vspa.Backend.Mir.copies_run
#print axioms Vspa.Backend.Mir.copyWord_call_ok
#print axioms Vspa.Backend.Mir.execG_exec
#print axioms Vspa.Backend.Mir.sumLo2_exec
#print axioms Vspa.Backend.Mir.sumLo2_call_ok
#print axioms Vspa.Backend.Mir.execG_exec
#print axioms Vspa.Backend.Mir.copy_loop
#print axioms Vspa.Backend.Mir.storeLoop_word
#print axioms Vspa.Backend.Mir.sumLo2Ab_exec
#print axioms Vspa.Backend.funGenC_soft_ok
#print axioms Vspa.Backend.callGen_soft_ok
#print axioms Vspa.Backend.Mir.fit_of_room
#print axioms Vspa.Backend.foreign_steps
#print axioms Vspa.Backend.Mir.ms_foreign
#print axioms Vspa.Backend.Steps.toRunK
#print axioms Vspa.Backend.Mir.execGF_execG
#print axioms Vspa.Backend.Mir.execU_same
#print axioms Vspa.Backend.Mir.execU_execG
#print axioms Vspa.Backend.Mir.runsGF_execG
#print axioms Vspa.Pack.BlockRun.packed_steps
#print axioms Vspa.Pack.BlockCheck.pok_of_check
#print axioms Vspa.Backend.steps_machine
#print axioms Vspa.Backend.StepsM.stop_unique
#print axioms Vspa.Pack.BlockRun.packed_steps_at
#print axioms Vspa.Pack.PackedMachine.packed_machine
#print axioms Vspa.Pack.PackedMachine.StepsMP.stop_unique
#print axioms Vspa.Pack.PackedMachine.StepsP.full
#print axioms Vspa.Backend.Steps.stop_unique
#print axioms Vspa.Pack.FullRun.full_machine
#print axioms Vspa.Pack.FullRun.textOk_img
#print axioms Vspa.Pack.FullRun.full_run
#print axioms Vspa.Pack.ProgPacked.Prg.full_returns
#print axioms Vspa.Pack.FullRun.panic_ok
#print axioms Vspa.Pack.FullRun.full_machineL
#print axioms Vspa.Pack.ProgPacked.Prg.full_total
#print axioms Vspa.Pack.ProgPacked.Prg.full_source
#print axioms Vspa.Pack.FullRun.runs_bits
#print axioms Vspa.Pack.FullRun.ker_steps
#print axioms Vspa.Proofs.sumLo2_keeps_ready
#print axioms Vspa.Backend.run_eq_run0
#print axioms Vspa.Backend.Steps.toRunK0
#print axioms Vspa.Backend.Mir.assign_ok
#print axioms Vspa.Backend.Mir.store_ok
#print axioms Vspa.Backend.Mir.testZero_ok
#print axioms Vspa.Backend.Mir.foreign_ok
#print axioms Vspa.Backend.Mir.call_pre
#print axioms Vspa.Backend.Mir.call_post
#print axioms Vspa.Backend.Mir.Linked.runs
#print axioms Vspa.Backend.Mir.entry_fn_ok
#print axioms Vspa.Backend.Mir.homes_ok
#print axioms Vspa.Backend.Mir.home_run
#print axioms Vspa.Backend.Mir.bare_ok
#print axioms Vspa.Backend.StepsIn.region
#print axioms Vspa.Pack.ProgPacked.Prg.bare_steps
#print axioms Vspa.Pack.ProgPacked.Prg.packed_leaf
#print axioms Vspa.Pack.ProgPacked.Prg.full_leaf
#print axioms Vspa.Pack.ProgPacked.Prg.packed
#print axioms Vspa.Pack.Reorder.reorder_sound
#print axioms Vspa.Pack.BlockCheck.Blk.ordOk_spec
#print axioms Vspa.Pack.ProgPacked.Prg.packed_returns
#print axioms Vspa.Pack.ProgPacked.Prg.packed_returnsK
#print axioms Vspa.Backend.OwnKernel.fok
#print axioms Vspa.Backend.OwnKernel.fok_base
#print axioms Vspa.Backend.OwnKernel.ksOk
#print axioms Vspa.Pack.ProgPacked.Prg.packed_total
#print axioms Vspa.Pack.ProgPacked.Prg.packed_source
#print axioms Vspa.Pack.ProgPacked.Prg.wake_total
#print axioms Vspa.Pack.ProgPacked.Prg.wake_again
#print axioms Vspa.Pack.ProgPacked.panicCode_run
#print axioms Vspa.Pack.ProgPacked.panicCode_ok
#print axioms Vspa.Backend.Mir.lay_carries
#print axioms Vspa.Backend.Mir.layBy_carries
#print axioms Vspa.Backend.Mir.init_carries
#print axioms Vspa.Backend.Mir.fill_carries
#print axioms Vspa.Backend.Mir.simp_carries
#print axioms Vspa.Backend.Mir.choose_carries
#print axioms Vspa.Backend.Mir.enters_carries
#print axioms Vspa.Backend.Mir.condOps_carries
#print axioms Vspa.Backend.Mir.roundsBy_carries
#print axioms Vspa.Backend.Mir.bits_carries
#print axioms Vspa.Backend.Mir.unroll_carries
#print axioms Vspa.Backend.Mir.tidy_carries
#print axioms Vspa.Backend.Mir.strideBy_carries
#print axioms Vspa.Backend.Mir.conBy_carries
#print axioms Vspa.Backend.Halves.step
#print axioms Vspa.Pack.ProgPacked.InDataMemory.place
#print axioms Vspa.Backend.Mir.near_carries
#print axioms Vspa.Backend.Mir.hs_post
#print axioms Vspa.Backend.Mir.home_runP
#print axioms Vspa.Backend.copyReq_iff
#print axioms Vspa.Backend.sumLo2Req_iff
#print axioms Vspa.Backend.bitrevReq_iff
#print axioms Vspa.Backend.copybitsReq_iff
#print axioms Vspa.Backend.copy_clause
#print axioms Vspa.Backend.sumLo2Text_req
#print axioms Vspa.Backend.sumLo2Text_ok
#print axioms Vspa.Backend.sum_toNat
#print axioms Vspa.Backend.copyText_req
#print axioms Vspa.Backend.copyText_ok
#print axioms Vspa.Backend.bitrevText_req
#print axioms Vspa.Backend.bitrevText_ok
#print axioms Vspa.Backend.bitrev_sem_ok
#print axioms Vspa.Backend.copyWord_toNat
#print axioms Vspa.Backend.word_bytes
#print axioms Vspa.Backend.answer_last
#print axioms Vspa.Backend.complete_plain
#print axioms Vspa.Backend.complete_fok
#print axioms Vspa.Pack.complete_packed
#print axioms Vspa.Pack.complete_told
#print axioms Vspa.Pack.ProgPacked.answer_after
#print axioms Vspa.Pack.ProgPacked.entryKernels_ok
#print axioms Vspa.Pack.ProgPacked.complete_entry
#print axioms Vspa.Pack.ProgPacked.Prg.wake_source
#print axioms Vspa.Pack.ProgPacked.panicReply_run
#print axioms Vspa.Pack.ProgPacked.panicReply_ok
#print axioms Vspa.Pack.MemOrder.block_mem
#print axioms Vspa.Pack.MemRun.safe_packed_of_check
#print axioms Vspa.Backend.StepsIn.safe
#print axioms Vspa.Pack.ProgPacked.Prg.packed_mem
#print axioms Vspa.Pack.FullRun.told_state
#print axioms Vspa.Pack.FullRun.told_panic
#print axioms Vspa.Pack.ProgPacked.Prg.told_moment
#print axioms Vspa.Proofs.lines_ok
#print axioms Vspa.Proofs.copybits_ok
#print axioms Vspa.Proofs.bitrev_ok
#print axioms Vspa.Pack.FullRun.ker_stores
#print axioms Vspa.Pack.FullRun.full_legs
#print axioms Vspa.Pack.FullRun.Legs.all
#print axioms Vspa.Pack.ProgPacked.Prg.reply_only
#print axioms Vspa.Pack.ProgPacked.Prg.packed_panics
#print axioms Vspa.Pack.ProgPacked.Prg.packed_panic_exit
#print axioms Vspa.Backend.Mir.entry_homes_ok
#print axioms Vspa.Proofs.copybitsKernel_holds
#print axioms Vspa.Backend.Mir.copybits_fok
#print axioms Vspa.Backend.copybitsEff_ok
#print axioms Vspa.Backend.Mir.copybits_fokM
#print axioms Vspa.Proofs.bitrev_keeps_ready
#print axioms Vspa.Backend.bitrevEff_ok
#print axioms Vspa.Backend.Mir.bitrev_fok
#print axioms Vspa.Backend.Mir.bitrev_fokM
#print axioms Vspa.Backend.vecAddEff_ok
#print axioms Vspa.Backend.Mir.vecAdd_fok
#print axioms Vspa.Backend.Mir.vecAdd_fokM
#print axioms Vspa.Backend.vecMulEff_ok
#print axioms Vspa.Backend.Mir.vecMul_fok
#print axioms Vspa.Backend.Mir.vecMul_fokM
#print axioms Vspa.Backend.Mir.orderBy_carries
#print axioms Vspa.Pack.FullRun.full_runL
#print axioms Vspa.Pack.FullRun.messageAux_ok
#print axioms Vspa.Pack.FullRun.told_full
#print axioms Vspa.Pack.FullRun.Through.lift
#print axioms Vspa.Pack.FullRun.reset_awake
#print axioms Vspa.Pack.ProgPacked.Prg.wake_full
#print axioms Vspa.Pack.ProgPacked.Prg.wake_ends
#print axioms Vspa.Pack.ProgPacked.Prg.message_closed
#print axioms Vspa.Pack.ProgPacked.Prg.message_answered
#print axioms Vspa.Backend.SourceGives.answers
#print axioms Vspa.Backend.Answers.quiet
#print axioms Vspa.Backend.Mir.weave_carries
#print axioms Vspa.Backend.Mir.flips_carries
#print axioms Vspa.Backend.Mir.walks_carries
#print axioms Vspa.Backend.Mir.indexes_carries
#print axioms Vspa.Backend.Mir.signs_carries
#print axioms Vspa.Backend.Mir.direct_ok
#print axioms Vspa.Pack.ProgPacked.Prg.direct_steps
#print axioms Vspa.Pack.ProgPacked.Prg.direct_source
#print axioms Vspa.Pack.ProgPacked.Prg.packed_direct
#print axioms Vspa.Pack.ProgPacked.Prg.full_direct
#print axioms Vspa.Machine.step_late
#print axioms Vspa.Machine.Walk.areas_ok
#print axioms Vspa.Backend.stores_checked
#print axioms Vspa.Backend.FullKernel.run
#print axioms Vspa.Backend.FullKernel.toOwn
#print axioms Vspa.Backend.Mir.own_fokM
#print axioms Vspa.Backend.Mir.execG_meet
#print axioms Vspa.Backend.Mir.execG_walk
#print axioms Vspa.Backend.Mir.meets_of
#print axioms Vspa.Backend.calls_of
#print axioms Vspa.Backend.answers_of
#print axioms Vspa.Pack.ProgPacked.Prg.message_answeredAt

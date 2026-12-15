import Expected.QuicSetLossTimerRFCRISCV64Epilogue
import Proofs.QuicSetLossTimerRFCRISCV64RestoreTail

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem epilogue_equal : EpilogueExpected := by
  intro mapping base conn sp value physical s addressed written storeStage start loaded released stage jump
    atPC atConn atValue atSP aligned zca0 zca1 zca2 zic0 zic1 fetch0 fetch1 fetch2 ram alignment
    lease alignRelease alignReturn alignJump zcaRelease zcaReturn zcaStage zicStage fetchRelease fetchReturn
  have commitRun := commit_block_equal mapping base conn value physical s atPC atConn atValue
    aligned zca0 zca1 zca2 zic0 zic1 fetch0 fetch1 fetch2 ram alignment
  have tailPC : start.regs.get? .PC = some (base + 334) := read_put _ _ _
  have tailSP : start.regs.get? .x2 = some sp := by
    simp (disch := decide) only [start, statusState, written, commitMemoryState, addressed,
      commitAddressState, read_put_other, wordRegs, atSP]
  obtain ⟨t, tail, result, returned, link, stack, r18, r19, r20, r9, status, mem⟩ :=
    restore_tail_equal mapping base sp start tailPC tailSP lease alignRelease alignReturn alignJump
      zcaRelease zcaReturn zcaStage zicStage fetchRelease fetchReturn
  refine ⟨t, commitRun.append tail, result, returned, link, stack, r18, r19, r20, r9, ?_, mem⟩
  exact status.trans ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
    (read_put _ _ _))

end Quic.SetLossTimer.RFC9002.RISCV64

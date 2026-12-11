import Expected.QuicTPIntRISCV64Stage
import Proofs.QuicTPIntRISCV64WriterBridge
import Proofs.QuicTPIntRISCV64WriterCall
import Proofs.QuicTPIntRISCV64WriterResult
import Proofs.QuicTPIntRISCV64CopyBytes
import Proofs.QuicTPIntRISCV64CopyCursor
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 1600000

theorem stage_equal : StageExpected := by
  intro s base stage v bound copied c e
  dsimp only
  let b := bridgeFinish s base stage v
  let w := writerState b base stage v 7
  let k := writerCallIndex stage
  obtain ⟨bridgeRun,bridgeMem,_,_,_,_,bridgeKept⟩ := writer_bridge_equal s base stage v e.bridge
  have bridgePath : CopyPath executeWriterBridge s (if stage = 0 then 2 else 1) b := by
    by_cases first : stage = 0
    · rw [if_pos first] at bridgeRun ⊢
      exact .step bridgeRun.1 (.step bridgeRun.2 (.done _))
    · rw [if_neg first] at bridgeRun ⊢
      exact .step bridgeRun (.done _)
  obtain ⟨m,img⟩ := e.fetch.fetch
  obtain ⟨t,trace,writerSteps,jump,ran,leafBase,leafLink,_,_,_,_,_,_,_,_,leafFrame,leafKept⟩ :=
    writer_call_equal b base stage v m e.setup e.fetch.atSiteEven e.fetch.targetEven e.fetch.zca
      e.fetch.landing e.fetch.stagedZca img c e.leaf
  obtain ⟨_,_,_,_,_,_,_,setupMem⟩ := writer_setup_equal b base stage v e.setup
  let a := stageCopyStart t base stage v copied
  let r := writerResultStage stage
  have result := e.returned t trace ran
  have copy := e.copy t trace ran
  obtain ⟨resultSteps,_,resultDst,_,_,resultMem,resultKept⟩ :=
    writer_result_equal t base stage (stageResultData v copied) result
  obtain ⟨selectRan,wordRan,byteRan,copyPC,copyKept,copyFrame,_⟩ := copy_equal a base r copied copy
  obtain ⟨finalDst,_⟩ := copy_cursor_equal a base r copied copy (resultDst.trans (congrArg some e.dst.symm))
  have bytes := (copy_bytes_equal a base r copied copy e.repr).2 e.injective
  refine ⟨t,trace,bridgePath,writerSteps,jump,ran,leafBase,leafLink,resultSteps,selectRan,wordRan,
    byteRan,copyPC,?_,bytes,?_,?_⟩
  · simpa only [e.dst] using finalDst
  · intro p copyOut leafOut valOut capOut ptrOut
    have leafOutside : ∀ j < 8+(Quic.Vput.encode (UInt64.ofBitVec v.value) bound).length,
        p ≠ (c.physical+BitVec.ofNat 64 j).toNat := by
      simpa only [e.bytes,stageWire,List.length_map] using leafOut
    have writerMem : c.initial.mem = (patchWord (patchWord (patchWord b v.valuePhysical v.value)
        v.capacityPhysical 8) v.cursorPhysical v.cursor).mem := by
      rw [e.leaf.state]
      exact setupMem
    exact (copyFrame p copyOut).trans ((congrArg (fun m => m[p]?) resultMem).trans
      ((leafFrame p leafOutside).trans ((congrArg (fun m => m[p]?) writerMem).trans
      ((patchWord_outside _ _ _ _ ptrOut).trans ((patchWord_outside _ _ _ _ capOut).trans
      ((patchWord_outside _ _ _ _ valOut).trans (congrArg (fun m => m[p]?) bridgeMem)))))))
  · intro r pc next link a0 a1 a2 a3 a4 a5
    exact (copyKept r pc next a0 a1 a2 a3 a4 a5).trans
      ((resultKept r pc next a0 a1 a2).trans
        ((leafKept r pc next link a0 a1 a2 a3 a4 a5).trans (bridgeKept r pc next a0 a1)))

end Quic.TPInt.RISCV64

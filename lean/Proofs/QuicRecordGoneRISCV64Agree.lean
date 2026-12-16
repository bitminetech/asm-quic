import Proofs.QuicRecordGoneRISCV64Execute
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {y : HandlerEnv a d}

/-- Queue and layout witnesses do not select machine executions. -/
theorem AckContext.agree {b b' : RefAcked.RISCV64.Invocation}
    (ctx : AckContext a d s b) (ctx' : AckContext a d s b')
    (stable : Stable a s)
    (raw : RefAcked.RISCV64.rawReturn b' (y.ack ctx' stable).deploy t) :
    RefAcked.RISCV64.rawReturn b (y.ack ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RefAcked.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have phys := ctx.physical.trans ctx'.physical.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases phys
  exact raw

theorem AckRun.unique {log} {u : RAMMachine} (h : AckRun y s log t)
    (other : ackRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RefAcked.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

/-- Queue and layout witnesses do not select machine executions. -/
theorem LossContext.agree {b b' : RefLost.RISCV64.Invocation}
    (ctx : LossContext a d s b) (ctx' : LossContext a d s b')
    (stable : Stable a s)
    (raw : RefLost.RISCV64.rawReturn b' (y.loss ctx' stable).deploy t) :
    RefLost.RISCV64.rawReturn b (y.loss ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RefLost.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have phys := ctx.physical.trans ctx'.physical.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases phys
  exact raw

theorem LossRun.unique {log} {u : RAMMachine} (h : LossRun y s log t)
    (other : lossRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RefLost.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.RecordGone.RISCV64
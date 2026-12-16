import Proofs.QuicRecordGoneX86Execute
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {y : HandlerEnv a d}

/-- Queue and layout witnesses do not select machine executions. -/
theorem AckContext.agree {b b' : RefAcked.X86_64.Invocation os}
    (ctx : AckContext a d s b) (ctx' : AckContext a d s b')
    (stable : Stable a s)
    (raw : RefAcked.X86_64.rawReturn b' (y.ack ctx' stable).deploy t) :
    RefAcked.X86_64.rawReturn b (y.ack ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RefAcked.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  cases b
  cases b'
  cases init
  cases caller
  cases size
  exact raw

theorem AckRun.unique {log} {u : Cpu} (h : AckRun y s log t)
    (other : ackRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RefAcked.X86_64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

/-- Queue and layout witnesses do not select machine executions. -/
theorem LossContext.agree {b b' : RefLost.X86_64.Invocation os}
    (ctx : LossContext a d s b) (ctx' : LossContext a d s b')
    (stable : Stable a s)
    (raw : RefLost.X86_64.rawReturn b' (y.loss ctx' stable).deploy t) :
    RefLost.X86_64.rawReturn b (y.loss ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RefLost.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  cases b
  cases b'
  cases init
  cases caller
  cases size
  exact raw

theorem LossRun.unique {log} {u : Cpu} (h : LossRun y s log t)
    (other : lossRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RefLost.X86_64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.RecordGone.X86_64
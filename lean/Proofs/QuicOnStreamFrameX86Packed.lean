import Proofs.QuicOnStreamFramePacked
import Proofs.QuicOnStreamFrameX86Clip

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure PackedState (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  base : Epilogue a m s
  pc : s.rip = (buffers a).entry + 187
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  payload : s.regs.r13 = a.b.data
  slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input
  args : Packed a.input os.profile (bytes s.mem)


theorem stagedEnd {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (d : Limited a s t) :
    wordAt (bytes t.mem) (arg a.b os.profile 16) = stop a.input := by
  have pos : arg a.b os.profile 16 = a.b.limitArgs os.profile := by cases os <;> rfl
  have same' := (k.view.agree e.geometry).trans same
  have st := k.staged
  change RxLimits.Request.mk (wordAt (bytes s.mem) (a.b.limitArgs os.profile + 0#64))
      (wordAt (bytes s.mem) (a.b.limitArgs os.profile + 8)) = _ at st
  rw [BitVec.add_zero] at st
  rw [pos,limitSaved a.input e.geometry nz same' (d.bytes_eq e nz) (limitLocals e.geometry).1.cell.read]
  have h := congrArg RxLimits.Request.endOffset st
  exact h

end Quic.OnStreamFrame.X86_64

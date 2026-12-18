import Proofs.QuicSegmentAddX86Step
import Proofs.QuicSegmentAddSaving

namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def frameBase (p : Buffers) := p.sp - 104

def frame_eq (p : Buffers) (os : OS) : frameBase p = p.fp os.profile := by cases os <;> rfl

def saved (a : Invocation os) : List Address :=
  [a.initial.regs.r15, a.initial.regs.r14, a.initial.regs.r13, a.initial.regs.r12, a.initial.regs.rbp, a.initial.regs.rbx]

def saveBase (p : Buffers) := frameBase p + 56

variable {v w : Address}

theorem Framed.word (e : Loaded load a) (f : Framed a s)
    (allowed : inside (buffers a).result v 8 ∨ inside (buffers a).arena v 8 ∨
      inside ((buffers a).scratch os.profile) v 8)
    (store : t.mem = s.mem.writeSize .q v w) : Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte allowed hi)


end Quic.SegmentAdd.X86_64

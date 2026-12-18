import Proofs.QuicRecordSentARM64CopySetup

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure CopyReady (a : Invocation os) (s : State) : Prop where
  held : Held a (placed a.b (original a) a.x.header) s
  flags : reg s 22 = BitVec.ofNat 64 a.x.flags
  amount : wordAt (bytes s.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes
  pc : s.pc = a.b.copy
  link : reg s 30 = a.b.entry + 148
  destination : reg s 0 = a.b.slot a.x + 24
  source : reg s 1 = a.b.request + 48
  size : reg s 2 = a.b.length os.profile

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩]

theorem enter_copy (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (flags : reg s 22 = BitVec.ofNat 64 a.x.flags) (amt : wordAt (bytes s.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 144)
    (state : reg s 0 = a.b.slot a.x + 24) (handle : reg s 1 = a.b.request + 48)
    (size : reg s 2 = a.b.length os.profile) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := op97ffd744 s
  refine ⟨t,site36 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.request,c.conn⟩,flags,amt,?_,?_,state,handle,size⟩
  · change s.pc + (-41712) = _
    rw [pc]
    exact copy_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

end Quic.RecordSent.ARM64

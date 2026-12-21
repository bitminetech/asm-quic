import Proofs.QuicFramesOutARM64InlineIter
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}


theorem inlineEnd (e : Loaded l a) (m : Inline a q base s 884 i 0) :
    ∃ t, Path engine os.profile a.b (byteLog a.b q i 0) s t ∧
      Active a t 904 (sizeCursor a.b q) ∧
      Placed base (bytes t.mem) (a.b.atByte (payloadStart a.b q)) (payloadBytes a.b q (bytes a.initial.mem)) ∧
      reg t 0 = (a.b.atByte (payloadEnd a.b q)) := by
  have done : i = sendCount a.b q := m.remaining
  have h := m.active
  have dst : reg s 0 = (a.b.atByte (payloadEnd a.b q)) := by
    unfold payloadEnd
    rw [← done,← atByte_add]
    exact m.dst
  have zero : reg s 2 = 0 := m.count
  have path := at_inst884 e h.frame h.live h.pc
  rw [inst884,if_pos zero] at path
  refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,m.filled.complete done,dst⟩
  change s.pc+20 = _
  rw [h.pc,BitVec.add_assoc];rfl

theorem inlineWalk (e : Loaded l a) (m : Inline a q base s 884 i n) :
    ∃ t, Path engine os.profile a.b (byteLog a.b q i n) s t ∧
      Active a t 904 (sizeCursor a.b q) ∧
      Placed base (bytes t.mem) (a.b.atByte (payloadStart a.b q)) (payloadBytes a.b q (bytes a.initial.mem)) ∧
      reg t 0 = (a.b.atByte (payloadEnd a.b q)) := by
  induction n generalizing i s with
  | zero => exact inlineEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := inlineByte e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.FramesOut.ARM64

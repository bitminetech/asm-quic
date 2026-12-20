import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86LimitSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

structure CreditAt (a : Invocation os) (s : Cpu) (q : Quic.StreamOut.State)
    (pc amount : Nat) : Prop where
  active : Active a s pc q.wire.length
  sent : s.regs.r8.toNat = q.sent
  last : s.regs.r9.toNat = a.b.q.queue.written
  bytesLeft : s.regs.rdx.toNat = amount

def unsentLog (b : Buffers) : List Event :=
  [⟨b.entry+1057,4,[(.read,b.stream+104,8)]⟩,
   ⟨b.entry+1061,4,[(.read,b.stream+96,8)]⟩,
   ⟨b.entry+1065,3,[]⟩,
   ⟨b.entry+1068,3,[]⟩]

theorem unsentScope (e : Loaded l a) : Scoped os.profile a.b (unsentLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1057)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) (show reads os.profile a.b (a.b.stream+104) 8 from
        .inl (g.streamRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1061)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads os.profile a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1065)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1068)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem unsent (e : Loaded l a) (src : DataAt a s 1057 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine os.profile a.b (unsentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1071 (a.b.q.queue.written - q.sent) := by
  have h := src.1
  have data := src.words e
  have p0 : s.rip = a.b.entry+1057 := h.pc
  have sent : (s.mem.readSize .q (s.regs.rbp+104)).toNat = q.sent := by
    rw [h.stream];exact data.sent
  have last : (s.mem.readSize .q (s.regs.rbp+96)).toNat = a.b.q.queue.written := by
    rw [h.stream];exact data.written
  let u1 := inst1057 s
  have r0 := at_inst1057 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+104,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry+1061 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1061 u1
  have r1 := at_inst1061 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,s.regs.rbp+96,8)]⟩] u1 u2 at r1
  rw [p1,h.stream] at r1
  have p2 : u2.rip = a.b.entry+1065 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1065 u2
  have r2 := at_inst1065 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+1068 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1068 u3
  have r3 := at_inst1068 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+1071 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2.append r3)),rfl,
    ⟨h.frame,p4,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    sent,last,wordSub last sent (initialCredit e.geometry prior).1⟩

end Quic.StreamOut.X86_64

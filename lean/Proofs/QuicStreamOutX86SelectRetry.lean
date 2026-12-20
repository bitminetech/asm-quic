import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86CheckEnd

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

def selectRetryLog (b : Buffers) : List Event :=
  [⟨b.entry+1031,4,[(.read,b.stream+96,8)]⟩,
   ⟨b.entry+1035,5,[]⟩,
   ⟨b.entry+1040,2,[]⟩,
   ⟨b.entry+1042,5,[]⟩,
   ⟨b.entry+1047,2,[]⟩]

theorem selectRetryScope (e : Loaded l a) : Scoped os.profile a.b (selectRetryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1031)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads os.profile a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1035)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1040)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1042)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1047)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem selectRetry (e : Loaded l a) (src : DataAt a s 1031 q) :
    ∃ t m, Path engine os.profile a.b (selectRetryLog a.b) s t ∧
      Selected a m q (retryFin a.b) .finish t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  have last : s.mem.readSize .q (s.regs.rbp+96) = BitVec.ofNat 64 a.b.q.queue.written := by
    rw [src.1.stream];exact wordFromNat (src.words e).written
  obtain ⟨h,m,bank,data⟩ := src
  have p0 : s.rip = a.b.entry+1031 := h.pc
  let u1 := inst1031 s
  have r0 := at_inst1031 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+96,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry+1035 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1035 u1
  have r1 := at_inst1035 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1040 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1040 u2
  have r2 := at_inst1040 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+1042 := by
    change u2.rip+2 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1042 u3
  have r3 := at_inst1042 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+1047 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1047 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨u4.rip,2,[]⟩] u4 (inst1047 u4) at r4
  rw [p4] at r4
  have path : Path engine os.profile a.b (selectRetryLog a.b) s (inst1047 u4) :=
    r0.append (r1.append (r2.append (r3.append r4)))
  have dest : u4.rip+2+114 = a.b.entry+1163 := by rw [p4];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1163) = true :=
    (e.executable _ (e.geometry.site (d := 1163) (by rw [size os];decide))).2
  rw [inst1047,dest,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,m,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,last,rfl,rfl,rfl⟩,data⟩

end Quic.StreamOut.X86_64

import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86TestFresh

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

def selectFreshLog (b : Buffers) : List Event :=
  [⟨b.entry+1155,3,[]⟩,
   ⟨b.entry+1158,5,[]⟩]

theorem selectFreshScope (e : Loaded l a) : Scoped os.profile a.b (selectFreshLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1155)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1158)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem selectFresh (e : Loaded l a) (src : DataAt a s 1155 q)
    (credit : CreditAt a s q 1155 (allowance a.b.q q))
    (flag : s.regs.rsi = (finWord (wantFin a.b.q q))) :
    ∃ t m, Path engine os.profile a.b (selectFreshLog a.b) s t ∧
      Selected a m q (freshJob a.b q) .fresh t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨h,m,bank,data⟩ := src
  have p0 : s.rip = a.b.entry+1155 := h.pc
  let u := inst1155 s
  have r0 := at_inst1155 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1158 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1158 u
  have r1 := at_inst1158 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,5,[]⟩] u v at r1
  rw [p1] at r1
  have p2 : v.rip = a.b.entry+1163 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,m,r0.append r1,⟨⟨h.frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    bank,wordFromNat credit.sent,flag,wordFromNat credit.bytesLeft,rfl⟩,data⟩

end Quic.StreamOut.X86_64

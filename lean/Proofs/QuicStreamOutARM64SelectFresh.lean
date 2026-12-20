import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64TestFresh

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def selectFreshLog (b : Buffers) : List Event :=
  [⟨b.entry+1068,4,[]⟩,
   ⟨b.entry+1072,4,[]⟩]

theorem selectFreshScope (e : Loaded l a) : Scoped os.profile a.b (selectFreshLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1068)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1072)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem selectFresh (e : Loaded l a) (src : DataAt a s 1068 q)
    (credit : CreditAt a s q 1068 (allowance a.b.q q))
    (flag : reg s 1 = (finWord (wantFin a.b.q q))) :
    ∃ t m, Path engine os.profile a.b (selectFreshLog a.b) s t ∧
      Selected a m q (freshJob a.b q) .fresh t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨h,m,bank,data⟩ := src
  have p0 : s.pc = a.b.entry+1068 := h.pc
  let u := inst1068 s
  have r0 := at_inst1068 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+1072 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1072 u
  have r1 := at_inst1072 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+1076 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,m,r0.append r1,⟨⟨h.frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
    bank,wordFromNat credit.sent,flag,wordFromNat credit.bytesLeft,rfl⟩,data⟩

end Quic.StreamOut.ARM64

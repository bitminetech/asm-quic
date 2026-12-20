import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64CheckEnd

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

def selectRetryLog (b : Buffers) : List Event :=
  [⟨b.entry+936,4,[]⟩,
   ⟨b.entry+940,4,[]⟩,
   ⟨b.entry+944,4,[]⟩,
   ⟨b.entry+948,4,[]⟩,
   ⟨b.entry+952,4,[]⟩]

theorem selectRetryScope (e : Loaded l a) : Scoped os.profile a.b (selectRetryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 936)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 940)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 944)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 948)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 952)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem selectRetry (e : Loaded l a) (src : DataAt a s 936 q)
    (last : reg s 11 = BitVec.ofNat 64 a.b.q.queue.written) :
    ∃ t m, Path engine os.profile a.b (selectRetryLog a.b) s t ∧
      Selected a m q (retryFin a.b) .finish t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨h,m,bank,data⟩ := src
  have p0 : s.pc = a.b.entry+936 := h.pc
  let u1 := inst936 s
  have r0 := at_inst936 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+936,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+940 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst940 u1
  have r1 := at_inst940 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+940,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+944 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst944 u2
  have r2 := at_inst944 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+944,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+948 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst948 u3
  have r3 := at_inst948 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+948,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+952 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst952 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+952,4,[]⟩] u4 (inst952 u4) at r4
  have path : Path engine os.profile a.b (selectRetryLog a.b) s (inst952 u4) :=
    r0.append (r1.append (r2.append (r3.append r4)))
  have dest : u4.pc+124 = a.b.entry+1076 := by rw [p4];simp only [BitVec.add_assoc];rfl
  exact ⟨_,m,path,⟨⟨h.frame,dest,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,last,rfl,rfl,rfl⟩,data⟩

end Quic.StreamOut.ARM64

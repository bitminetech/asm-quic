import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64DispatchSites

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

def testStatusLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1136,4,[]⟩]

theorem testStatusScope (e : Loaded l a) : Scoped os.profile a.b (testStatusLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testStatus (e : Loaded l a) (src : Dispatched a q job sel tag ans s) :
    ∃ t, Path engine os.profile a.b (testStatusLog os.profile a.b) s t ∧
      Active a t (if reply ans = .failed then 1216 else 1140) q.wire.length ∧
      bytes t.mem = bytes s.mem ∧ reg t 24 = sel.word := by
  have h := src.active
  have take : BitVec.ofNat 64 ans.status ≠ 0 ↔ reply ans = .failed := by
    cases ans <;> simp [reply,StreamFrame.Result.status]
  have p0 : s.pc = a.b.entry + 1136 := h.pc
  have path := at_inst1136 e h.frame h.live p0
  change Path engine os.profile a.b (testStatusLog os.profile a.b) s (inst1136 s) at path
  rw [inst1136,src.status] at path
  by_cases no : reply ans = .failed
  · have loc : s.pc+80 = a.b.entry+1216 := by rw [p0,BitVec.add_assoc];rfl
    rw [if_pos (take.mpr no),loc] at path
    rw [if_pos no]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,src.selector⟩
  · have loc : s.pc+4 = a.b.entry+1140 := by rw [p0,BitVec.add_assoc];rfl
    rw [if_neg (mt take.mp no),loc] at path
    rw [if_neg no]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,src.selector⟩

end Quic.StreamOut.ARM64

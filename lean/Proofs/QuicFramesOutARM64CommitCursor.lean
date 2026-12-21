import Proofs.QuicFramesOutARM64CommitSites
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


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

def commitCursorLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+904,4,[]⟩]

theorem commitCursorScope (e : Loaded l a) : Scoped os.profile a.b (commitCursorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 904)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem commitCursor (e : Loaded l a) (before : PayloadDone a s q) :
    ∃ t, Path engine os.profile a.b (commitCursorLog os.profile a.b) s t ∧
      Active a t 908 (payloadEnd a.b q) ∧ (bytes t.mem) = (bytes s.mem) := by
  have h := before.active
  have p0 : s.pc = a.b.entry+904 := h.pc
  let u1 := inst904 s
  have r0 := at_inst904 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+904,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+908 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,before.dst,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,rfl⟩

end Quic.FramesOut.ARM64

import Proofs.QuicFramesOutX86CommitSites
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

def commitCursorLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+957,3,[]⟩]

theorem commitCursorScope (e : Loaded l a) : Scoped os.profile a.b (commitCursorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 957)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem commitCursor (e : Loaded l a) (before : PayloadDone a s q) :
    ∃ t, Path engine os.profile a.b (commitCursorLog os.profile a.b) s t ∧
      Active a t 960 (payloadEnd a.b q) ∧ (bytes t.mem) = (bytes s.mem) := by
  have h := before.active
  have p0 : s.rip = a.b.entry+957 := h.pc
  let u1 := inst957 s
  have r0 := at_inst957 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+960 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.sprec,h.space,h.connection,before.dst,h.limit,h.live,h.direction,h.ambient⟩,rfl⟩

end Quic.FramesOut.X86_64

import Proofs.QuicFramesOutARM64CommitCursor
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

def packRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+920,4,[]⟩,
   ⟨b.entry+924,4,[]⟩]

theorem packRefScope (e : Loaded l a) : Scoped os.profile a.b (packRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 920)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 924)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem packRef (e : Loaded l a) (h : Active a s 920 n)
    (left : reg s 9 = q.sent.toBitVec) (right : reg s 12 = (sendWord a.b q)) :
    ∃ t, Path engine os.profile a.b (packRefLog os.profile a.b) s t ∧
      Active a t 928 n ∧ (bytes t.mem) = (bytes s.mem) ∧
      reg t 0 = 1 ∧ reg t 4 = refWord a.b q := by
  have p0 : s.pc = a.b.entry+920 := h.pc
  let u1 := inst920 s
  have r0 := at_inst920 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+920,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+924 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst924 u1
  have r1 := at_inst924 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+924,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+928 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨_,r0.append (r1),⟨h.frame,p2,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,rfl,rfl,?_⟩
  change reg s 9 ||| (reg s 12 <<< 48) = _
  rw [left,right,BitVec.or_comm]
  rfl

end Quic.FramesOut.ARM64

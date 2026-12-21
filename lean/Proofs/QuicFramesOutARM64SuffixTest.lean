import Proofs.QuicFramesOutARM64ZeroSites
import Proofs.QuicFramesOutWord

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

def suffixTestLog (b : Buffers) : List Event :=
  [⟨b.entry+428,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[]⟩]

theorem suffixTestScope (e : Loaded l a) : Scoped os.profile a.b (suffixTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem suffixTest (e : Loaded l a) (h : Active a s 428 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (suffixTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 ≠ 0 then 444 else 440) n := by
  have p0 : s.pc = a.b.entry + 428 := h.pc
  have value : s.mem.read64 (reg s 19+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst428 s
  have r0 := at_inst428 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+428,4,[(.read,reg s 19+72,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 432 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst432 u1
  have r1 := at_inst432 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+432,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 436 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst436 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+436,4,[]⟩] u2 (inst436 u2) at r2
  have path : Path engine os.profile a.b (suffixTestLog a.b) s (inst436 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .NE u2.pstate = decide (flags &&& 1024 ≠ 0) := by
    change (!((s.mem.read64 (reg s 19+72) &&& 1024) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst436,branch] at path
  by_cases chosen : flags &&& 1024 ≠ 0
  · have target : u2.pc+8 = a.b.entry+444 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+440 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

import Proofs.QuicFramesOutARM64PayloadSpill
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


def chooseCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+828,4,[]⟩,
   ⟨b.entry+832,4,[]⟩,
   ⟨b.entry+836,4,[]⟩]

theorem chooseCopyScope (e : Loaded l a) : Scoped os.profile a.b (chooseCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 828)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 832)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem chooseCopyAt {alignedPath : Prop} [Decidable alignedPath]
    (align : (a.b.atByte (payloadStart a.b q) ||| sourceAt a.b q) &&& 7 = 0 ↔ alignedPath)
    (e : Loaded l a) (before : Pointers a s 828 q) :
    ∃ t, Path engine os.profile a.b (chooseCopyLog os.profile a.b) s t ∧
      Pointers a t (if alignedPath then 840 else 856) q := by
  have h := before.active
  have p0 : s.pc = a.b.entry+828 := h.pc
  let u1 := inst828 s
  have r0 := at_inst828 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+828,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+832 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst832 u1
  have r1 := at_inst832 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+832,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+836 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst836 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+836,4,[]⟩] u2 (inst836 u2) at r2
  have path : Path engine os.profile a.b (chooseCopyLog os.profile a.b) s (inst836 u2) :=
    (r0.append (r1)).append r2
  have test : ConditionHolds .NE u2.pstate = decide (¬ alignedPath) := by
    change (!(((reg s 0 ||| reg s 1) &&& 7) == 0)) = _
    rw [before.dst,before.src]
    apply Bool.eq_iff_iff.mpr
    simp
    exact not_congr align
  rw [inst836,test] at path
  by_cases ok : alignedPath
  · simp only [decide_eq_true_eq,if_neg (show ¬ ¬alignedPath from fun bad => bad ok),if_pos ok] at path ⊢
    have next : u2.pc+4 = a.b.entry+840 := by rw [p2,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,before.dst,before.src,before.state⟩
  · have target : u2.pc+20 = a.b.entry+856 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos ok,if_neg ok,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,before.dst,before.src,before.state⟩

theorem chooseCopy (e : Loaded l a) (before : Pointers a s 828 q) :
    ∃ t, Path engine os.profile a.b (chooseCopyLog os.profile a.b) s t ∧
      Pointers a t (if copyAligned a.b q (payloadStart a.b q) then 840 else 856) q :=
  chooseCopyAt (copyMask _ _ _) e before

end Quic.FramesOut.ARM64

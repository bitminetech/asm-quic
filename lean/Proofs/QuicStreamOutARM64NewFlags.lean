import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64NewSites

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

open Arm64
variable {n : Nat}

def finRequestedLog (b : Buffers) : List Event :=
  [⟨b.entry+1024,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+1028,4,[]⟩,
   ⟨b.entry+1032,4,[]⟩,
   ⟨b.entry+1036,4,[]⟩]

theorem finRequestedScope (e : Loaded l a) : Scoped os.profile a.b (finRequestedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1024)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from
        .inl (g.streamRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1028)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1032)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1036)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem finRequested (e : Loaded l a) (src : CreditAt a s q 1024 n)
    (flags : guardWord a.b s = q.flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (finRequestedLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if q.flags.toBitVec &&& 16 = 0 then 1060 else 1040) n ∧
      reg t 9 = q.flags.toBitVec ∧ reg t 1 = 0 := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1024 := h.pc
  have read : s.mem.read64 (reg s 20+48) = q.flags.toBitVec := by rw [h.stream];exact flags
  let u1 := inst1024 s
  have r0 := at_inst1024 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+1024,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry+1028 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1028 u1
  have r1 := at_inst1028 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1028,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+1032 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1032 u2
  have r2 := at_inst1032 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1032,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+1036 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1036 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+1036,4,[]⟩] u3 (inst1036 u3) at r3
  have path : Path engine os.profile a.b (finRequestedLog a.b) s (inst1036 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : ConditionHolds .EQ u3.pstate = decide (q.flags.toBitVec &&& 16 = 0) := by
    change (((s.mem.read64 (reg s 20+48) &&& 16) == 0)) = _
    rw [read]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst1036,branch] at path
  by_cases take : q.flags.toBitVec &&& 16 = 0
  · have target : u3.pc+24 = a.b.entry+1060 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
      src.sent,src.last,src.bytesLeft⟩,read,rfl⟩
  · have target : u3.pc+4 = a.b.entry+1040 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
      src.sent,src.last,src.bytesLeft⟩,read,rfl⟩

def alreadySentLog (b : Buffers) : List Event :=
  [⟨b.entry+1040,4,[]⟩,
   ⟨b.entry+1044,4,[]⟩]

theorem alreadySentScope (e : Loaded l a) : Scoped os.profile a.b (alreadySentLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1040)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1044)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem alreadySent (e : Loaded l a) (src : CreditAt a s q 1040 n)
    (flags : reg s 9 = q.flags.toBitVec) (zero : reg s 1 = 0) :
    ∃ t, Path engine os.profile a.b (alreadySentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if q.flags.toBitVec &&& 32 ≠ 0 then 1060 else 1048) n ∧
      reg t 9 = q.flags.toBitVec ∧ reg t 1 = 0 := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1040 := h.pc
  let u1 := inst1040 s
  have r0 := at_inst1040 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+1040,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+1044 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1044 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1044,4,[]⟩] u1 (inst1044 u1) at r1
  have path : Path engine os.profile a.b (alreadySentLog a.b) s (inst1044 u1) :=
    r0.append (r1)
  have branch : ConditionHolds .NE u1.pstate = decide (q.flags.toBitVec &&& 32 ≠ 0) := by
    change (!((reg s 9 &&& 32) == 0)) = _
    rw [flags]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst1044,branch] at path
  by_cases take : q.flags.toBitVec &&& 32 ≠ 0
  · have target : u1.pc+16 = a.b.entry+1060 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
      src.sent,src.last,src.bytesLeft⟩,flags,zero⟩
  · have target : u1.pc+4 = a.b.entry+1048 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
      src.sent,src.last,src.bytesLeft⟩,flags,zero⟩

end Quic.StreamOut.ARM64

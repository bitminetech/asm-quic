import Proofs.QuicFramesOutARM64PingSites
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

def pingSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+1052,4,[]⟩,
   ⟨b.entry+1056,4,[]⟩]

theorem pingSpaceScope (e : Loaded l a) : Scoped os.profile a.b (pingSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1052) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1056) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingSpace (e : Loaded l a) (h : Active a s 1052 n) :
    ∃ t, Path engine os.profile a.b (pingSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 1160 else 1060) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst1052 s
  have r0 := at_inst1052 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+1056 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1056 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (pingSpaceLog a.b) s (inst1056 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (a.b.space ≠ 2) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst1056,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.pc+104 = a.b.entry+1160 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+1060 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def applicationSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+952,4,[]⟩,
   ⟨b.entry+956,4,[]⟩]

theorem applicationSpaceScope (e : Loaded l a) : Scoped os.profile a.b (applicationSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 952) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 956) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem applicationSpace (e : Loaded l a) (h : Active a s 952 n) :
    ∃ t, Path engine os.profile a.b (applicationSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 1028 else 960) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst952 s
  have r0 := at_inst952 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+956 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst956 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (applicationSpaceLog a.b) s (inst956 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (a.b.space ≠ 2) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst956,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.pc+72 = a.b.entry+1028 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+960 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def probeTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1040,4,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+1044,4,[]⟩,
   ⟨b.entry+1048,4,[]⟩]

theorem probeTestScope (e : Loaded l a) : Scoped os.profile a.b (probeTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1040)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 1044)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1048)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem probeTest (e : Loaded l a) (h : Active a s 1040 n) {flags : Address}
    (data : s.mem.read64 a.b.sprec = flags) :
    ∃ t, Path engine os.profile a.b (probeTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 8 ≠ 0 then 1072 else 1052) n := by
  have p0 : s.pc = a.b.entry + 1040 := h.pc
  have value : s.mem.read64 (reg s 26) = flags := by
    rw [h.sprec]; exact data
  let u1 := inst1040 s
  have r0 := at_inst1040 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.sprec];exact .inl (ackRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+1040,4,[(.read,reg s 26,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry + 1044 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst1044 u1
  have r1 := at_inst1044 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1044,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 1048 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst1048 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1048,4,[]⟩] u2 (inst1048 u2) at r2
  have path : Path engine os.profile a.b (probeTestLog a.b) s (inst1048 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .NE u2.pstate = decide (flags &&& 8 ≠ 0) := by
    change (!((s.mem.read64 (reg s 26) &&& 8) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst1048,branch] at path
  by_cases chosen : flags &&& 8 ≠ 0
  · have target : u2.pc+24 = a.b.entry+1072 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+1052 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def elicitingTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1028,4,[(.read,b.packet+40,8)]⟩,
   ⟨b.entry+1032,4,[]⟩,
   ⟨b.entry+1036,4,[]⟩]

theorem elicitingTestScope (e : Loaded l a) : Scoped os.profile a.b (elicitingTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1028)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.packet+40,8)) (show reads os.profile a.b (a.b.packet+40) 8 from .inr (.inr (.inl g.packetFlagsRange))))) ?_
  refine Scoped.cons (g.observed (d := 1032)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1036)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem elicitingTest (e : Loaded l a) (h : Active a s 1028 n) {flags : Address}
    (data : s.mem.read64 (a.b.packet+40) = flags) :
    ∃ t, Path engine os.profile a.b (elicitingTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 ≠ 0 then 1148 else 1040) n := by
  have p0 : s.pc = a.b.entry + 1028 := h.pc
  have value : s.mem.read64 (reg s 23+40) = flags := by
    rw [h.packet]; exact data
  let u1 := inst1028 s
  have r0 := at_inst1028 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.packet];exact .inr (.inr (.inl e.geometry.packetFlagsRange))))
  change Path engine os.profile a.b [⟨a.b.entry+1028,4,[(.read,reg s 23+40,8)]⟩] s u1 at r0
  rw [h.packet] at r0
  have p1 : u1.pc = a.b.entry + 1032 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst1032 u1
  have r1 := at_inst1032 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1032,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 1036 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst1036 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1036,4,[]⟩] u2 (inst1036 u2) at r2
  have path : Path engine os.profile a.b (elicitingTestLog a.b) s (inst1036 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .NE u2.pstate = decide (flags &&& 2 ≠ 0) := by
    change (!((s.mem.read64 (reg s 23+40) &&& 2) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst1036,branch] at path
  by_cases chosen : flags &&& 2 ≠ 0
  · have target : u2.pc+112 = a.b.entry+1148 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+1040 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

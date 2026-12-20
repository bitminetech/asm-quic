import Proofs.QuicFramesOutARM64ReadKeys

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

variable {n : Nat} {flags : Address}

def appAvailLog (b : Buffers) : List Event :=
  [⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩]

theorem appAvailScope (e : Loaded l a) : Scoped os.profile a.b (appAvailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appAvail (e : Loaded l a) (h : Active a s 484 n)
    (data : reg s 9 = flags) :
    ∃ t, Path engine os.profile a.b (appAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 ≠ 0 then 1160 else 492) n := by
  let u := inst484 s
  have p1 : u.pc = a.b.entry+488 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r0 := at_inst484 e h.frame h.live h.pc
  have r1 := at_inst488 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (appAvailLog a.b) s (inst488 u) := by
    exact r0.append r1
  have test : Arm64.ConditionHolds .NE u.pstate = decide (flags &&& 2 ≠ 0) := by
    change (!((reg s 9 &&& 2) == 0)) = _
    rw [data]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst488,test] at path
  by_cases take : flags &&& 2 ≠ 0
  · have target : u.pc+672 = a.b.entry+1160 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+492 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def hsAvailLog (b : Buffers) : List Event :=
  [⟨b.entry+532,4,[]⟩,
   ⟨b.entry+536,4,[]⟩]

theorem hsAvailScope (e : Loaded l a) : Scoped os.profile a.b (hsAvailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 536)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem hsAvail (e : Loaded l a) (h : Active a s 532 n)
    (data : reg s 9 = flags) :
    ∃ t, Path engine os.profile a.b (hsAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 = 0 then 548 else 540) n ∧ reg t 9 = flags := by
  let u := inst532 s
  have p1 : u.pc = a.b.entry+536 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r0 := at_inst532 e h.frame h.live h.pc
  have r1 := at_inst536 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (hsAvailLog a.b) s (inst536 u) := by
    exact r0.append r1
  have test : Arm64.ConditionHolds .EQ u.pstate = decide (flags &&& 2 = 0) := by
    change ((reg s 9 &&& 2) == 0) = _
    rw [data]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst536,test] at path
  by_cases take : flags &&& 2 = 0
  · have target : u.pc+12 = a.b.entry+548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,data⟩
  · have target : u.pc+4 = a.b.entry+540 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,data⟩

def hsDiscardLog (b : Buffers) : List Event :=
  [⟨b.entry+540,4,[]⟩,
   ⟨b.entry+544,4,[]⟩]

theorem hsDiscardScope (e : Loaded l a) : Scoped os.profile a.b (hsDiscardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 540)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 544)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem hsDiscard (e : Loaded l a) (h : Active a s 540 n)
    (data : reg s 9 = flags) :
    ∃ t, Path engine os.profile a.b (hsDiscardLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 4 = 0 then 1160 else 548) n := by
  let u := inst540 s
  have p1 : u.pc = a.b.entry+544 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r0 := at_inst540 e h.frame h.live h.pc
  have r1 := at_inst544 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (hsDiscardLog a.b) s (inst544 u) := by
    exact r0.append r1
  have test : Arm64.ConditionHolds .EQ u.pstate = decide (flags &&& 4 = 0) := by
    change ((reg s 9 &&& 4) == 0) = _
    rw [data]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst544,test] at path
  by_cases take : flags &&& 4 = 0
  · have target : u.pc+616 = a.b.entry+1160 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

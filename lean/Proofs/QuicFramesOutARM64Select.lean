import Proofs.QuicFramesOutARM64CloseSites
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

def appCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+280,4,[]⟩,⟨b.entry+284,4,[]⟩]

theorem appCloseScope (e : Loaded l a) : Scoped os.profile a.b (appCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 280) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appClose (e : Loaded l a) (h : Active a s 280 n) {flags : Address}
    (data : reg s 9 = flags) :
    ∃ t, Path engine os.profile a.b (appCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 = 0 then 332 else 288) n := by
  let u2 := inst280 s
  have r1 := at_inst280 e h.frame h.live h.pc
  have p2 : u2.pc = a.b.entry+284 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r2 := at_inst284 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+284,4,[]⟩] u2 (inst284 u2) at r2
  have path : Path engine os.profile a.b (appCloseLog a.b) s (inst284 u2) :=
    r1.append r2
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 1024 = 0) := by
    change (((reg s 9 &&& 1024) == 0)) = _
    rw [data]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst284,branch] at path
  by_cases chosen : flags &&& 1024 = 0
  · have target : u2.pc+48 = a.b.entry+332 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+288 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def spaceLog (b : Buffers) : List Event :=
  [⟨b.entry+288,4,[]⟩,
   ⟨b.entry+292,4,[]⟩]

theorem spaceScope (e : Loaded l a) : Scoped os.profile a.b (spaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 288) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 292) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem spaceGuard (e : Loaded l a) (h : Active a s 288 n) :
    ∃ t, Path engine os.profile a.b (spaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 304 else 296) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst288 s
  have r0 := at_inst288 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+292 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst292 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (spaceLog a.b) s (inst292 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (a.b.space ≠ 2) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst292,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.pc+12 = a.b.entry+304 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+296 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

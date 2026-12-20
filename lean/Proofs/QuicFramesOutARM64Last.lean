import Proofs.QuicFramesOutARM64LastSites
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

def final2Log (b : Buffers) : List Event :=
  [⟨b.entry+444,4,[]⟩,
   ⟨b.entry+448,4,[]⟩]

theorem final2Scope (e : Loaded l a) : Scoped os.profile a.b (final2Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem final2Guard (e : Loaded l a) (h : Active a s 444 n) :
    ∃ t, Path engine os.profile a.b (final2Log a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space = 2 then 548 else 452) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst444 s
  have r0 := at_inst444 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+448 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst448 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (final2Log a.b) s (inst448 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (a.b.space = 2) := by
    change (ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact eq
  rw [inst448,flag] at path
  by_cases take : a.b.space = 2
  · have target : u.pc+100 = a.b.entry+548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+452 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def final1Log (b : Buffers) : List Event :=
  [⟨b.entry+492,4,[]⟩,
   ⟨b.entry+496,4,[]⟩]

theorem final1Scope (e : Loaded l a) : Scoped os.profile a.b (final1Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 492) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem final1Guard (e : Loaded l a) (h : Active a s 492 n) :
    ∃ t, Path engine os.profile a.b (final1Log a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space = 1 then 548 else 500) n := by
  have eq : BitVec.ofNat 64 a.b.space = 1 ↔ a.b.space = 1 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst492 s
  have r0 := at_inst492 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+496 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst496 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (final1Log a.b) s (inst496 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (a.b.space = 1) := by
    change (ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(1#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact eq
  rw [inst496,flag] at path
  by_cases take : a.b.space = 1
  · have target : u.pc+52 = a.b.entry+548 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+500 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

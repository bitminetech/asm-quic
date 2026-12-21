import Proofs.QuicFramesOutARM64AckSites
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

def CountReg (s : Arm64.State) (v : Address) := reg s 9 = v

theorem ackRange {p : Profile} {b : Buffers} (g : Geometry p b) :
    inside b.state b.sprec 8 ∧ b.sprec.toNat%8 = 0 :=
  ⟨by simpa using g.spaceRead (i := 0) (by decide),
   by simpa using g.spaceAligned (i := 0) (by decide) (by decide)⟩

def ackNowLog (b : Buffers) : List Event :=
  [⟨b.entry+100,4,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+104,4,[]⟩,
   ⟨b.entry+108,4,[]⟩]

theorem ackNowScope (e : Loaded l a) : Scoped os.profile a.b (ackNowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackNow (e : Loaded l a) (h : Active a s 100 n) {flags : Address}
    (data : s.mem.read64 a.b.sprec = flags) :
    ∃ t, Path engine os.profile a.b (ackNowLog a.b) s t ∧ t.mem = s.mem ∧ (∀ v, CountReg s v → CountReg t v) ∧
      Active a t (if flags &&& 16 ≠ 0 then 176 else 112) n := by
  have p0 : s.pc = a.b.entry + 100 := h.pc
  have value : s.mem.read64 (reg s 26) = flags := by
    rw [h.sprec]; exact data
  let u1 := inst100 s
  have r0 := at_inst100 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.sprec];exact .inl (ackRange e.geometry).1))
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[(.read,reg s 26,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry + 104 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst104 u1
  have r1 := at_inst104 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+104,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 108 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst108 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[]⟩] u2 (inst108 u2) at r2
  have path : Path engine os.profile a.b (ackNowLog a.b) s (inst108 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .NE u2.pstate = decide (flags &&& 16 ≠ 0) := by
    change (!((s.mem.read64 (reg s 26) &&& 16) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst108,branch] at path
  by_cases chosen : flags &&& 16 ≠ 0
  · have target : u2.pc+68 = a.b.entry+176 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,(fun _ h => h),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+112 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,(fun _ h => h),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def ackSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+116,4,[]⟩,
   ⟨b.entry+120,4,[]⟩]

theorem ackSpaceScope (e : Loaded l a) : Scoped os.profile a.b (ackSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 116) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackSpace (e : Loaded l a) (h : Active a s 116 n) :
    ∃ t, Path engine os.profile a.b (ackSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 176 else 124) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst116 s
  have r0 := at_inst116 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+120 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst120 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (ackSpaceLog a.b) s (inst120 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (a.b.space ≠ 2) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst120,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.pc+56 = a.b.entry+176 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+124 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

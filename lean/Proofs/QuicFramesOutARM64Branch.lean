import Proofs.QuicFramesOutARM64BranchSites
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

theorem cmpEq (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

def phaseLog (b : Buffers) : List Event :=
  [⟨b.entry+76,4,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩]

theorem phaseScope (e : Loaded l a) : Scoped os.profile a.b (phaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 76) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.connection+8,8))
      (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 80) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem phaseBranch (e : Loaded l a) (h : Active a s 76 n)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (phaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.phase = 3 then 256 else 88) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have loc : reg s 19+8 = a.b.connection+8 := by rw [h.connection]
  have fit : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.read64 (reg s 19+8) = a.b.phase.toBitVec := by
    rw [loc,read_word _ _ fit]
    exact bank.phase g e.fields (fun _ ok => read_word _ _ ok)
  have eq : (a.b.phase.toBitVec = 3) ↔ a.b.phase = 3 := by
    exact phase_eq _
  let u := inst76 s
  have r0 := at_inst76 e h.frame h.live h.pc
    (h.frame.read e _ _ (by rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.read,reg s 19+8,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+80 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst80 (s := u) e h.frame h.live p1
  let v := inst80 u
  have p2 : v.pc = a.b.entry+84 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst84 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (phaseLog a.b) s (inst84 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .EQ v.pstate = decide (a.b.phase = 3) := by
    change ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 19+8)) (~~~(3#64)) true).2 = _
    rw [value,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact eq
  rw [inst84,flag] at path
  by_cases take : a.b.phase = 3
  · have target : v.pc+172 = a.b.entry+256 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : v.pc+4 = a.b.entry+88 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

def rangesLog (b : Buffers) : List Event :=
  [⟨b.entry+88,4,[(.read,b.sprec+72,8)]⟩,
   ⟨b.entry+92,4,[]⟩]

theorem rangesScope (e : Loaded l a) : Scoped os.profile a.b (rangesLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 88) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.sprec+72,8))
      (show reads os.profile a.b (a.b.sprec+72) 8 from .inl (g.spaceRead (i := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 92) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rangesBranch (e : Loaded l a) (h : Active a s 88 n)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (rangesLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.ranges.length = 0 then 564 else 96) n := by
  have g := e.geometry
  have hit := g.spaceRead (i := 72) (by decide)
  have loc : reg s 26+72 = a.b.sprec+72 := by rw [h.sprec]
  have fit : (a.b.sprec+72).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.read64 (reg s 26+72) = wordAt (bytes s.mem) (a.b.sprec+72) := by
    rw [loc,read_word _ _ fit]
  have eq : (wordAt (bytes s.mem) (a.b.sprec+72) = 0) ↔ a.b.ranges.length = 0 := by
    rw [← BitVec.toNat_inj,bank.ranges g e.fields (fun _ ok => read_word _ _ ok)];rfl
  let u := inst88 s
  have r0 := at_inst88 e h.frame h.live h.pc
    (h.frame.read e _ _ (by rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+88,4,[(.read,reg s 26+72,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+92 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst92 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (rangesLog a.b) s (inst92 u) := by
    exact r0.append r1
  have val : reg u 9 = wordAt (bytes s.mem) (a.b.sprec+72) := value
  simp only [inst92,val,eq] at path
  by_cases take : a.b.ranges.length = 0
  · have target : u.pc+472 = a.b.entry+564 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+96 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64

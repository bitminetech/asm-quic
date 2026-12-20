import Proofs.QuicFramesOutX86BranchSites
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

theorem cmpEq (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

def phaseLog (b : Buffers) : List Event :=
  [⟨b.entry+65,5,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+70,6,[]⟩]

theorem phaseScope (e : Loaded l a) : Scoped os.profile a.b (phaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 65) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.connection+8,8))
      (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 70) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem phaseBranch (e : Loaded l a) (h : Active a s 65 n)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (phaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.phase = 3 then 283 else 76) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have loc : s.regs.rbx+8 = a.b.connection+8 := by rw [h.connection]
  have fit : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.readSize .q (s.regs.rbx+8) = a.b.phase.toBitVec := by
    rw [loc,read_word _ _ fit]
    exact bank.phase g e.fields (fun _ ok => read_word _ _ ok)
  have eq : (a.b.phase.toBitVec = 3) ↔ a.b.phase = 3 := by
    exact phase_eq _
  let v := inst65 s
  have r0 := at_inst65 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rbx+8,8)]⟩] s v at r0
  rw [h.pc,loc] at r0
  have p1 : v.rip = a.b.entry+70 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst70 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (phaseLog a.b) s (inst70 v) := by
    simpa [observe,p1,phaseLog] using r0.append r1
  have flag : Cc.e.eval v.flags = decide (a.b.phase = 3) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 3 s.flags) = _
    simp only [value,cmpEq,eq]
  rw [inst70,flag] at path
  by_cases take : a.b.phase = 3
  · have target : v.rip+6+207 = a.b.entry+283 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+283) = true :=
      (e.executable _ (g.site (d := 283) (by rw [size os];decide))).2
    simp [take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+6 = a.b.entry+76 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def rangesLog (b : Buffers) : List Event :=
  [⟨b.entry+76,5,[(.read,b.sprec+72,8)]⟩,
   ⟨b.entry+81,6,[]⟩]

theorem rangesScope (e : Loaded l a) : Scoped os.profile a.b (rangesLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 76) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.sprec+72,8))
      (show reads os.profile a.b (a.b.sprec+72) 8 from .inl (g.spaceRead (i := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 81) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rangesBranch (e : Loaded l a) (h : Active a s 76 n)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (rangesLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.ranges.length = 0 then 608 else 87) n := by
  have g := e.geometry
  have hit := g.spaceRead (i := 72) (by decide)
  have loc : s.regs.r14+72 = a.b.sprec+72 := by rw [h.sprec]
  have fit : (a.b.sprec+72).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.readSize .q (s.regs.r14+72) = wordAt (bytes s.mem) (a.b.sprec+72) := by
    rw [loc,read_word _ _ fit]
  have eq : (wordAt (bytes s.mem) (a.b.sprec+72) = 0) ↔ a.b.ranges.length = 0 := by
    rw [← BitVec.toNat_inj,bank.ranges g e.fields (fun _ ok => read_word _ _ ok)];rfl
  let v := inst76 s
  have r0 := at_inst76 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.r14+72,8)]⟩] s v at r0
  rw [h.pc,loc] at r0
  have p1 : v.rip = a.b.entry+81 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst81 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (rangesLog a.b) s (inst81 v) := by
    simpa [observe,p1,rangesLog] using r0.append r1
  have flag : Cc.e.eval v.flags = decide (a.b.ranges.length = 0) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.r14+72)) 0 s.flags) = _
    simp only [value,cmpEq,eq]
  rw [inst81,flag] at path
  by_cases take : a.b.ranges.length = 0
  · have target : v.rip+6+521 = a.b.entry+608 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+608) = true :=
      (e.executable _ (g.site (d := 608) (by rw [size os];decide))).2
    simp [take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+6 = a.b.entry+87 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64

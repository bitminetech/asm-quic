import Proofs.QuicConnTellX86Compare

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

open Quic.StreamFree.Registered (wordAt)

def wantLog (b : Buffers) : List Event :=
  [⟨b.entry+29,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+33,6,[]⟩,
   ⟨b.entry+39,6,[]⟩]

theorem wantScope (e : Loaded l a) : Scoped os.profile a.b (wantLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 29)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 33)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 39)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem wantStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 29)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (wantLog a.b) u0 t ∧
      Active a t (if v &&& 2 = 0 then 283 else 45) ∧
      bytes t.mem = bytes u0.mem ∧ t.regs.rax = v := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+29 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst29 (s := u0) e act.frame act.live p0
  let u1 := inst29 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+33 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst33 (s := u1) e act.frame act.live p1
  let u2 := inst33 u1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+39 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : Cc.e.eval u2.flags = decide (v &&& 2 = 0) := by
    change Cc.e.eval (Flags.logic .q ((u0.mem.readSize .q (u0.regs.rbx+72)) &&& 2) u1.undefBit.1 u1.flags) = _
    rw [val,testBit]
  have r2 := at_inst39 (s := u2) e act.frame act.live p2
  simp only [inst39,test,decide_eq_true_eq] at r2
  by_cases take : v &&& 2 = 0
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+283) = true :=
      (e.executable _ (g.site (d := 283) (by rw [size os];decide))).2
    have tgt : u2.rip+6+238 = a.b.entry+283 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+283}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+6 = a.b.entry+45 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+45}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,val⟩

def knownLog (b : Buffers) : List Event :=
  [⟨b.entry+45,6,[]⟩,
   ⟨b.entry+51,6,[]⟩]

theorem knownScope (e : Loaded l a) : Scoped os.profile a.b (knownLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 45)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 51)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem knownStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 45)
    (prev : u0.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (knownLog a.b) u0 t ∧
      Active a t (if v &&& 1 ≠ 0 then 283 else 57) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+45 := act.pc
  have r0 := at_inst45 (s := u0) e act.frame act.live p0
  let u1 := inst45 u0
  change Path engine os.profile a.b [⟨u0.rip,6,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+51 := by
    change u0.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ne.eval u1.flags = decide (v &&& 1 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q ((u0.regs.rax) &&& 1) u0.undefBit.1 u0.flags)) = _
    rw [prev,testBit]
    apply Bool.eq_iff_iff.mpr
    simp
  have r1 := at_inst51 (s := u1) e act.frame act.live p1
  simp only [inst51,test,decide_eq_true_eq] at r1
  by_cases take : v &&& 1 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+283) = true :=
      (e.executable _ (g.site (d := 283) (by rw [size os];decide))).2
    have tgt : u1.rip+6+226 = a.b.entry+283 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+283}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+57 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+57}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

def phaseLog (b : Buffers) : List Event :=
  [⟨b.entry+57,5,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+62,6,[]⟩]

theorem phaseScope (e : Loaded l a) : Scoped os.profile a.b (phaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 57)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem phaseStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 57)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v) :
    ∃ t, Path engine os.profile a.b (phaseLog a.b) u0 t ∧
      Active a t (if v ≠ 2 then 283 else 68) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+57 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst57 (s := u0) e act.frame act.live p0
  let u1 := inst57 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+8,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+62 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ne.eval u1.flags = decide (v ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q (u0.mem.readSize .q (u0.regs.rbx+8)) 2 u0.flags)) = _
    rw [sameValue,val]
    by_cases h : v = 2 <;> simp [h]
  have r1 := at_inst62 (s := u1) e act.frame act.live p1
  simp only [inst62,test,decide_eq_true_eq] at r1
  by_cases take : v ≠ 2
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+283) = true :=
      (e.executable _ (g.site (d := 283) (by rw [size os];decide))).2
    have tgt : u1.rip+6+215 = a.b.entry+283 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+283}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+68 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+68}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

end Quic.ConnTell.X86_64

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

def eligibleLog (b : Buffers) : List Event :=
  [⟨b.entry+283,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+291,2,[]⟩]

theorem eligibleScope (e : Loaded l a) : Scoped os.profile a.b (eligibleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 283)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 291)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem eligibleStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 283)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (eligibleLog a.b) u0 t ∧
      Active a t (if v &&& 1 = 0 then 399 else 293) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+283 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst283 (s := u0) e act.frame act.live p0
  let u1 := inst283 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+291 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.e.eval u1.flags = decide (v &&& 1 = 0) := by
    change Cc.e.eval (Flags.logic .q ((u0.mem.readSize .q (u0.regs.rbx+72)) &&& 1) u0.undefBit.1 u0.flags) = _
    rw [val,testBit]
  have r1 := at_inst291 (s := u1) e act.frame act.live p1
  simp only [inst291,test,decide_eq_true_eq] at r1
  by_cases take : v &&& 1 = 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+399) = true :=
      (e.executable _ (g.site (d := 399) (by rw [size os];decide))).2
    have tgt : u1.rip+2+106 = a.b.entry+399 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+399}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+293 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+293}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

def activeLog (b : Buffers) : List Event :=
  [⟨b.entry+293,5,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+298,2,[]⟩]

theorem activeScope (e : Loaded l a) : Scoped os.profile a.b (activeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 293)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem activeStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 293)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v) :
    ∃ t, Path engine os.profile a.b (activeLog a.b) u0 t ∧
      Active a t (if v ≠ 2 then 399 else 300) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+293 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst293 (s := u0) e act.frame act.live p0
  let u1 := inst293 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+8,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+298 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ne.eval u1.flags = decide (v ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q (u0.mem.readSize .q (u0.regs.rbx+8)) 2 u0.flags)) = _
    rw [sameValue,val]
    by_cases h : v = 2 <;> simp [h]
  have r1 := at_inst298 (s := u1) e act.frame act.live p1
  simp only [inst298,test,decide_eq_true_eq] at r1
  by_cases take : v ≠ 2
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+399) = true :=
      (e.executable _ (g.site (d := 399) (by rw [size os];decide))).2
    have tgt : u1.rip+2+99 = a.b.entry+399 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+399}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+300 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+300}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

end Quic.ConnTell.X86_64

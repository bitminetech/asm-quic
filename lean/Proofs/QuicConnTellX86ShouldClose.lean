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

def pendingGoneLog (b : Buffers) : List Event :=
  [⟨b.entry+399,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+403,6,[]⟩,
   ⟨b.entry+409,6,[]⟩]

theorem pendingGoneScope (e : Loaded l a) : Scoped os.profile a.b (pendingGoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 399)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 409)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem pendingGoneStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 399)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (pendingGoneLog a.b) u0 t ∧
      Active a t (if v &&& 4 = 0 then 669 else 415) ∧
      bytes t.mem = bytes u0.mem ∧ t.regs.rax = v := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+399 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst399 (s := u0) e act.frame act.live p0
  let u1 := inst399 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+403 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst403 (s := u1) e act.frame act.live p1
  let u2 := inst403 u1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+409 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : Cc.e.eval u2.flags = decide (v &&& 4 = 0) := by
    change Cc.e.eval (Flags.logic .q ((u0.mem.readSize .q (u0.regs.rbx+72)) &&& 4) u1.undefBit.1 u1.flags) = _
    rw [val,testBit]
  have r2 := at_inst409 (s := u2) e act.frame act.live p2
  simp only [inst409,test,decide_eq_true_eq] at r2
  by_cases take : v &&& 4 = 0
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+669) = true :=
      (e.executable _ (g.site (d := 669) (by rw [size os];decide))).2
    have tgt : u2.rip+6+254 = a.b.entry+669 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+669}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+6 = a.b.entry+415 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+415}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,val⟩

def earlyLog (b : Buffers) : List Event :=
  [⟨b.entry+415,5,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+420,6,[]⟩]

theorem earlyScope (e : Loaded l a) : Scoped os.profile a.b (earlyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 415)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem earlyStep (e : Loaded l a) {u0 : Cpu} {v fl : Address}
    (act : Active a u0 415)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v)
    (prev : u0.regs.rax = fl) :
    ∃ t, Path engine os.profile a.b (earlyLog a.b) u0 t ∧
      Active a t (if v.toNat < 3 then 669 else 426) ∧
      bytes t.mem = bytes u0.mem ∧ t.regs.rax = fl := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+415 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst415 (s := u0) e act.frame act.live p0
  let u1 := inst415 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+8,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+420 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.b.eval u1.flags = decide (v.toNat < 3) := by
    exact (unsignedBelow (u0.mem.readSize .q (u0.regs.rbx+8)) 3 u0.flags).trans (by rw [val];rfl)
  have r1 := at_inst420 (s := u1) e act.frame act.live p1
  simp only [inst420,test,decide_eq_true_eq] at r1
  by_cases take : v.toNat < 3
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+669) = true :=
      (e.executable _ (g.site (d := 669) (by rw [size os];decide))).2
    have tgt : u1.rip+6+243 = a.b.entry+669 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+669}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,prev⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+426 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+426}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,prev⟩

def visibleLog (b : Buffers) : List Event :=
  [⟨b.entry+426,6,[]⟩,
   ⟨b.entry+432,2,[]⟩]

theorem visibleScope (e : Loaded l a) : Scoped os.profile a.b (visibleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 426)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem visibleStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 426)
    (prev : u0.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (visibleLog a.b) u0 t ∧
      Active a t (if v &&& 1 ≠ 0 then 544 else 434) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+426 := act.pc
  have r0 := at_inst426 (s := u0) e act.frame act.live p0
  let u1 := inst426 u0
  change Path engine os.profile a.b [⟨u0.rip,6,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+432 := by
    change u0.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ne.eval u1.flags = decide (v &&& 1 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q ((u0.regs.rax) &&& 1) u0.undefBit.1 u0.flags)) = _
    rw [prev,testBit]
    apply Bool.eq_iff_iff.mpr
    simp
  have r1 := at_inst432 (s := u1) e act.frame act.live p1
  simp only [inst432,test,decide_eq_true_eq] at r1
  by_cases take : v &&& 1 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+544) = true :=
      (e.executable _ (g.site (d := 544) (by rw [size os];decide))).2
    have tgt : u1.rip+2+110 = a.b.entry+544 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+544}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+434 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+434}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

def inboundLog (b : Buffers) : List Event :=
  [⟨b.entry+434,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+439,6,[]⟩]

theorem inboundScope (e : Loaded l a) : Scoped os.profile a.b (inboundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 434)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads os.profile a.b (a.b.connection+16) 8 from .inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 439)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem inboundStep (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 434)
    (input : wordAt (bytes u0.mem) (a.b.connection+16) = v) :
    ∃ t, Path engine os.profile a.b (inboundLog a.b) u0 t ∧
      Active a t (if v ≠ 0 then 664 else 445) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+434 := act.pc
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+16) = v := by
    have fit : (a.b.connection+16).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst434 (s := u0) e act.frame act.live p0
  let u1 := inst434 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rbx+16,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+439 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ne.eval u1.flags = decide (v ≠ 0) := by
    change (!Cc.e.eval (Flags.sub .q (u0.mem.readSize .q (u0.regs.rbx+16)) 0 u0.flags)) = _
    rw [sameValue,val]
    by_cases h : v = 0 <;> simp [h]
  have r1 := at_inst439 (s := u1) e act.frame act.live p1
  simp only [inst439,test,decide_eq_true_eq] at r1
  by_cases take : v ≠ 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+664) = true :=
      (e.executable _ (g.site (d := 664) (by rw [size os];decide))).2
    have tgt : u1.rip+6+219 = a.b.entry+664 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+664}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+445 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+445}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl⟩

end Quic.ConnTell.X86_64

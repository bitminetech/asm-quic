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

def rootLog (b : Buffers) : List Event :=
  [⟨b.entry+300,7,[(.read,b.connection+2184,8)]⟩]

theorem rootScope (e : Loaded l a) : Scoped os.profile a.b (rootLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2184,8)) (.inl (g.connRead (d := 2184) (by decide) (by decide))))) ?_
  exact .empty


theorem rootStep (e : Loaded l a) {u0 : Cpu} {v : Address} (act : Active a u0 300)
    (input : wordAt (bytes u0.mem) (a.b.connection+2184) = v) :
    ∃ t, Path engine os.profile a.b (rootLog a.b) u0 t ∧ Active a t 307 ∧
      t.regs.rbp = v ∧ bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+300 := act.pc
  have hit := g.connRead (d := 2184) (n := 8) (by decide) (by decide)
  have loc : u0.regs.rbx = a.b.connection := act.connection
  have val : u0.mem.readSize .q (u0.regs.rbx+2184) = v := by
    have fit : (a.b.connection+2184).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst300 (s := u0) e act.frame act.live p0
  let u1 := inst300 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,u0.regs.rbx+2184,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+307 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨act.frame,p1,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.direction,act.ambient⟩,val,rfl⟩

def againLog (b : Buffers) : List Event :=
  [⟨b.entry+397,2,[]⟩]

theorem againScope (e : Loaded l a) : Scoped os.profile a.b (againLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 397)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem againStep (e : Loaded l a) {v : Address} (act : Active a s 397)
    (ptr : s.regs.rbp = v) :
    ∃ t, Path engine os.profile a.b (againLog a.b) s t ∧ Active a t 307 ∧
      t.regs.rbp = v ∧ bytes t.mem = bytes s.mem := by
  have step := at_inst397 (s := s) e act.frame act.live act.pc
  have canon : canonical (a.b.entry+307) = true :=
    (e.executable _ (e.geometry.site (d := 307) (by rw [size os];decide))).2
  have tgt : s.rip+2+(-92) = a.b.entry+307 := by
    rw [act.pc];simp only [BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s (inst397 s) at step
  rw [inst397,tgt,Cpu.setRipChecked,if_pos canon,act.pc] at step
  exact ⟨_,step,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.direction,act.ambient⟩,ptr,rfl⟩

def indexLog (b : Buffers) : List Event :=
  [⟨b.entry+307,4,[]⟩,
   ⟨b.entry+311,2,[]⟩]

theorem indexScope (e : Loaded l a) : Scoped os.profile a.b (indexLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 307)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 311)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem indexStep (e : Loaded l a) {v : Address} (act : Active a s 307)
    (ptr : s.regs.rbp = v) :
    ∃ t, Path engine os.profile a.b (indexLog a.b) s t ∧ Active a t (if v = -1 then 399 else 313) ∧
      t.regs.rbp = v ∧ bytes t.mem = bytes s.mem := by
  have p0 : s.rip = a.b.entry+307 := act.pc
  have r0 := at_inst307 (s := s) e act.frame act.live p0
  let u1 := inst307 s
  change Path engine os.profile a.b [⟨s.rip,4,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+311 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.e.eval u1.flags = decide (v = -1) := by
    exact (sameValue s.regs.rbp (-1) s.flags).trans (by rw [ptr])
  have r1 := at_inst311 (s := u1) e act.frame act.live p1
  simp only [inst311,test,decide_eq_true_eq] at r1
  by_cases take : v = -1
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.rip+2+86 = a.b.entry+399 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+399) = true :=
      (e.executable _ (e.geometry.site (d := 399) (by rw [size os];decide))).2
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+399}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.direction,act.ambient⟩,ptr,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+313 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+313}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.direction,act.ambient⟩,ptr,rfl⟩

end Quic.ConnTell.X86_64

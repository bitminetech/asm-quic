import Proofs.QuicConnTellDetails
import Proofs.QuicConnTellX86RecordFields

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

open Quic.StreamFree.Registered (wordAt written)
variable {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def announcedLog (b : Buffers) : List Event :=
  [⟨b.entry+267,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+271,4,[]⟩,
   ⟨b.entry+275,4,[]⟩,
   ⟨b.entry+279,4,[(.write,b.connection+72,8)]⟩]

theorem announcedScope (e : Loaded l a) : Scoped os.profile a.b (announcedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 271)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 275)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 279)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem announcedStep (e : Loaded l a) (act : Active a s 267)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (announcedLog a.b) s t ∧
      Active a t 283 ∧
      Installed os.profile a.b (written m (a.b.connection+72) ((v ||| 1) &&& ~~~2)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+267 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst267 (s := u0) e act.frame act.live p0
  let u1 := inst267 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+271 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst271 (s := u1) e act.frame act.live p1
  let u2 := inst271 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+275 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst275 (s := u2) e act.frame act.live p2
  let u3 := inst275 u2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+279 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst279 (s := u3) e act.frame act.live p3
  let u4 := inst279 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.write,s.regs.rbx+72,8)]⟩] u3 u4 at r3
  rw [p3,loc] at r3
  have p4 : u4.rip = a.b.entry+283 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u4) (w := ((v ||| 1) &&& ~~~2)) wr
    (by rw [← loc,← val];rfl)
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,bank.updateFlags g store⟩

def goneLog (b : Buffers) : List Event :=
  [⟨b.entry+664,5,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]

theorem goneScope (e : Loaded l a) : Scoped os.profile a.b (goneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 664) (by rw [size os];decide) (by decide) ?_) .empty
  intro op h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact .inl (g.connRead (d := 72) (by decide) (by decide))

theorem goneStep (e : Loaded l a) (act : Active a s 664)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (goneLog a.b) s t ∧
      Active a t 669 ∧
      Installed os.profile a.b (written m (a.b.connection+72) (v &&& ~~~4)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+664 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst664 (s := u0) e act.frame act.live p0
  let u1 := inst664 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+669 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u1) (w := (v &&& ~~~4)) wr
    (by rw [← loc,← val];rfl)
  exact ⟨u1,r0,⟨frame,p1,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,bank.updateFlags g store⟩

end Quic.ConnTell.X86_64

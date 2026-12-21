import Proofs.QuicConnTellRecord
import Proofs.QuicConnTellX86PublishCopy
import Proofs.QuicConnTellX86IdentitySites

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

variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {n : Nat}

def socketArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+202,4,[]⟩,
   ⟨b.entry+206,4,[]⟩,
   ⟨b.entry+210,5,[]⟩,
   ⟨b.entry+215,5,[(.write,cell p b (countSlot p),8)]⟩,
   ⟨b.entry+220,5,[]⟩]

theorem socketArgsScope (e : Loaded l a) : Scoped os.profile a.b (socketArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 202)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 206)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 215)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b (countSlot os.profile),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem socketArgs (e : Loaded l a) (act : Active a s 202)
    (ptr : s.regs.rbp = record) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : CopySpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (socketArgsLog os.profile a.b) s t ∧
      CopyArgs a (socketMove a.b record) 32 t ∧ t.regs.rbp = record ∧
      Installed os.profile a.b m (bytes t.mem) (copySlots a 32 slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+202 := act.pc
  have addr : s.regs.rsp+32 = cell os.profile a.b (countSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (roomFit os.profile)
  have r0 := at_inst202 (s := u0) e act.frame act.live p0
  let u1 := inst202 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+206 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst206 (s := u1) e act.frame act.live p1
  let u2 := inst206 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+210 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst210 (s := u2) e act.frame act.live p2
  let u3 := inst210 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+215 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst215 (s := u3) e act.frame act.live p3
  let u4 := inst215 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,s.regs.rsp+32,8)]⟩] u3 u4 at r3
  rw [p3,addr] at r3
  have p4 : u4.rip = a.b.entry+220 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u4) (w := BitVec.ofNat 64 32) wr
    (by rw [← addr];rfl)
  have r4 := at_inst220 (s := u4) e frame act.live p4
  let u5 := inst220 u4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+225 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨frame,p5,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,
    congrArg (fun v : Address => v+48) ptr,
    congrArg (fun v : Address => v+40) act.connection,addr⟩,ptr,
    bank.push g (roomFit _) (by cases os <;> decide) fresh store⟩

def keyArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+241,4,[]⟩,
   ⟨b.entry+245,7,[]⟩,
   ⟨b.entry+252,5,[(.write,cell p b (countSlot p),8)]⟩,
   ⟨b.entry+257,5,[]⟩]

theorem keyArgsScope (e : Loaded l a) : Scoped os.profile a.b (keyArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 241)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 245)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b (countSlot os.profile),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 257)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyArgs (e : Loaded l a) (act : Active a s 241)
    (ptr : s.regs.rbp = record) (len : s.regs.rdx = (BitVec.ofNat 64 n))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : CopySpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (keyArgsLog os.profile a.b) s t ∧
      CopyArgs a (keyMove a.b record) n t ∧ t.regs.rbp = record ∧
      Installed os.profile a.b m (bytes t.mem) (copySlots a n slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+241 := act.pc
  have addr : s.regs.rsp+32 = cell os.profile a.b (countSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (roomFit os.profile)
  have r0 := at_inst241 (s := u0) e act.frame act.live p0
  let u1 := inst241 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+245 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst245 (s := u1) e act.frame act.live p1
  let u2 := inst245 u1
  change Path engine os.profile a.b [⟨u1.rip,7,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+252 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst252 (s := u2) e act.frame act.live p2
  let u3 := inst252 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,s.regs.rsp+32,8)]⟩] u2 u3 at r2
  rw [p2,addr] at r2
  have p3 : u3.rip = a.b.entry+257 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u3) (w := BitVec.ofNat 64 n) wr
    (by rw [← addr,← len];rfl)
  have r3 := at_inst257 (s := u3) e frame act.live p3
  let u4 := inst257 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+262 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,
    congrArg (fun v : Address => v+88) ptr,
    congrArg (fun v : Address => v+2392) act.connection,addr⟩,ptr,
    bank.push g (roomFit _) (by cases os <;> decide) fresh store⟩

end Quic.ConnTell.X86_64

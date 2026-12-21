import Proofs.QuicConnTellX86NextSlot
import Proofs.QuicConnTellVisitWords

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
variable {i : Nat} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def saveOffsetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+356,3,[]⟩,
   ⟨b.entry+359,3,[]⟩,
   ⟨b.entry+362,5,[(.write,scratchAt p b 16,8)]⟩]

theorem saveOffsetScope (e : Loaded l a) : Scoped os.profile a.b (saveOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 359)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  exact .empty

theorem saveOffset (e : Loaded l a) (act : Active a s 356)
    (ptr : s.regs.rbp = v)
    (bank : Installed os.profile a.b m (bytes s.mem) ((sharedOffset os.profile+24,streamWord a.b i)::slots))
    (fresh : VisitSpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (saveOffsetLog os.profile a.b) s t ∧
      Active a t 367 ∧ t.regs.rbp = v ∧
      Installed os.profile a.b m (bytes t.mem) (pairSlots os.profile a.b i slots) := by
  have g := e.geometry
  let u0 := s
  have addr : s.regs.rsp+48 = cell os.profile a.b (sharedOffset os.profile+16) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.rip = a.b.entry+356 := act.pc
  have wr := g.cellWrite (inputFit os.profile)
  have r0 := at_inst356 (s := u0) e act.frame act.live p0
  let u1 := inst356 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+359 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst359 (s := u1) e act.frame act.live p1
  let u2 := inst359 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+362 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst362 (s := u2) e act.frame act.live p2
  let u3 := inst362 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,s.regs.rsp+48,8)]⟩] u2 u3 at r2
  rw [p2,addr] at r2
  have p3 : u3.rip = a.b.entry+367 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : u2.regs.rcx = StreamFree.word a.b.layout.conn := by
    change s.regs.rbx - s.regs.r15 = _
    rw [act.connection,act.arena,arenaDelta]
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u3) (w := StreamFree.word a.b.layout.conn) wr
    (by rw [← addr,← val];rfl)
  exact ⟨u3,r0.append (r1.append r2),⟨fr,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,
    bank.pair g fresh store⟩

def saveReserveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+367,4,[(.read,b.reserve,8)]⟩,
   ⟨b.entry+371,5,[(.write,scratchAt p b 32,8)]⟩]

theorem saveReserveScope (e : Loaded l a) : Scoped os.profile a.b (saveReserveLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 367)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.reserve,8)) (g.reserveRead))) ?_
  refine Scoped.cons (g.observed (d := 371)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 32,8)) (g.cellWrite (reserveFit _)))) ?_
  exact .empty

theorem saveReserve (e : Loaded l a) (act : Active a s 367)
    (ptr : s.regs.rbp = v)
    (bank : Installed os.profile a.b m (bytes s.mem) (pairSlots os.profile a.b i slots))
    (fresh : VisitSpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (saveReserveLog os.profile a.b) s t ∧
      Active a t 376 ∧ t.regs.rbp = v ∧
      Installed os.profile a.b m (bytes t.mem) (visitSlots os.profile a.b m i slots) := by
  have g := e.geometry
  let u0 := s
  have addr : s.regs.rsp+64 = cell os.profile a.b (sharedOffset os.profile+32) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.rip = a.b.entry+367 := act.pc
  have wr := g.cellWrite (reserveFit os.profile)
  have r0 := at_inst367 (s := u0) e act.frame act.live p0
  let u1 := inst367 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.r12,8)]⟩] u0 u1 at r0
  rw [p0,act.reserve] at r0
  have p1 : u1.rip = a.b.entry+371 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst371 (s := u1) e act.frame act.live p1
  let u2 := inst371 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+64,8)]⟩] u1 u2 at r1
  rw [p1,addr] at r1
  have p2 : u2.rip = a.b.entry+376 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have val : u1.regs.rcx = wordAt (bytes s.mem) a.b.reserve := by
    change s.mem.readSize .q s.regs.r12 = _
    rw [act.reserve,read_word _ a.b.reserve g.reserveWord]
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u2) (w := wordAt (bytes s.mem) a.b.reserve) wr
    (by rw [← addr,← val];rfl)
  exact ⟨u2,r0.append r1,⟨fr,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,
    bank.triple g fresh store⟩

end Quic.ConnTell.X86_64

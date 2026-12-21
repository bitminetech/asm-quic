import Proofs.QuicOnAckX86RecordArgs

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (subinside)

def retirePointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+364,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+369,3,[]⟩,
   ⟨b.entry+372,5,[(.read,cell p b 8,8),(.write,cell p b 8,8)]⟩]

theorem retirePointerScope (e : Loaded l a) : Scoped os.profile a.b (retirePointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 369)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) ?_) ?_
  · have hit := g.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)
    exact pairAccess (x := (.read,cell os.profile a.b 8,8)) (y := (.write,cell os.profile a.b 8,8))
      (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))) (.inr hit)
  exact .empty

theorem retirePointer (e : Loaded l a) (act : Active a q s 364)
    (bank : Installed os.profile a.b u (bytes s.mem) ((88,v)::scanSlots a q k m z n)) :
    ∃ t, Path engine os.profile a.b (retirePointerLog os.profile a.b) s t ∧
      Indexed a q k m u z (n+1) t 377 ∧ t.regs.rax = (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 88) (w := 8) (by cases os <;> decide) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+364 := act.pc
  have r0 := at_inst364 (s := u0) e act.frame act.live p0
  let u1 := inst364 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+88,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+369 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst369 (s := u1) e act.frame act.live p1
  let u2 := inst369 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+372 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst372 (s := u2) e act.frame act.live p2
  let u3 := inst372 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rsp+8,8),(.write,u2.regs.rsp+8,8)]⟩] u2 u3 at r2
  rw [p2,show u2.regs.rsp = a.b.fp os.profile from act.sp] at r2
  have p3 : u3.rip = a.b.entry+377 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : u1.regs.rax = v := by
    change s.mem.readSize .q (s.regs.rsp+88) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch hit)).trans (bank.value _ _ List.mem_cons_self)
  have fit : 8+8 ≤ frame os.profile := by cases os <;> decide
  have atIx := g.frameWord fit (by decide)
  have sp : u2.regs.rsp = a.b.fp os.profile := act.sp
  have count : u2.mem.readSize .q (u2.regs.rsp+8) = n := by
    rw [sp]
    exact (read_word _ _ (subvalid g.scratch atIx)).trans (bank.drop.value _ _ List.mem_cons_self)
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u2) (t := u3) (x := cell os.profile a.b 8) (w := n+1)
    (.inr atIx) (by
      change u2.mem.writeSize .q (u2.regs.rsp+8) ((u2.mem.readSize .q (u2.regs.rsp+8))+1) = _
      rw [count,sp];rfl)
  have slots := bank.drop.drop.push g (i := 8) (w := n+1) fit (by decide)
    (by unfold localSlots;split <;> simp [stageSlots,saved]) mem
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨fr,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,slots.drop⟩,slots.value _ _ List.mem_cons_self⟩,?_⟩
  change u1.regs.rax + u1.regs.r15 = _
  rw [val,show u1.regs.r15 = a.b.arena from act.arena,BitVec.add_comm]

def growthPointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+741,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+746,3,[]⟩,
   ⟨b.entry+749,5,[(.read,cell p b 8,8),(.write,cell p b 8,8)]⟩]

theorem growthPointerScope (e : Loaded l a) : Scoped os.profile a.b (growthPointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 741)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 749)
    (by rw [size os];decide) (by decide) ?_) ?_
  · have hit := g.frameWord (off := 8) (w := 8) (by cases os <;> decide) (by decide)
    exact pairAccess (x := (.read,cell os.profile a.b 8,8)) (y := (.write,cell os.profile a.b 8,8))
      (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))) (.inr hit)
  exact .empty

theorem growthPointer (e : Loaded l a) (act : Active a q s 741)
    (bank : Installed os.profile a.b u (bytes s.mem) ((88,v)::scanSlots a q k m z n)) :
    ∃ t, Path engine os.profile a.b (growthPointerLog os.profile a.b) s t ∧
      Indexed a q k m u z (n+1) t 754 ∧ t.regs.rax = (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 88) (w := 8) (by cases os <;> decide) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+741 := act.pc
  have r0 := at_inst741 (s := u0) e act.frame act.live p0
  let u1 := inst741 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+88,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+746 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst746 (s := u1) e act.frame act.live p1
  let u2 := inst746 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+749 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst749 (s := u2) e act.frame act.live p2
  let u3 := inst749 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rsp+8,8),(.write,u2.regs.rsp+8,8)]⟩] u2 u3 at r2
  rw [p2,show u2.regs.rsp = a.b.fp os.profile from act.sp] at r2
  have p3 : u3.rip = a.b.entry+754 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : u1.regs.rax = v := by
    change s.mem.readSize .q (s.regs.rsp+88) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch hit)).trans (bank.value _ _ List.mem_cons_self)
  have fit : 8+8 ≤ frame os.profile := by cases os <;> decide
  have atIx := g.frameWord fit (by decide)
  have sp : u2.regs.rsp = a.b.fp os.profile := act.sp
  have count : u2.mem.readSize .q (u2.regs.rsp+8) = n := by
    rw [sp]
    exact (read_word _ _ (subvalid g.scratch atIx)).trans (bank.drop.value _ _ List.mem_cons_self)
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u2) (t := u3) (x := cell os.profile a.b 8) (w := n+1)
    (.inr atIx) (by
      change u2.mem.writeSize .q (u2.regs.rsp+8) ((u2.mem.readSize .q (u2.regs.rsp+8))+1) = _
      rw [count,sp];rfl)
  have slots := bank.drop.drop.push g (i := 8) (w := n+1) fit (by decide)
    (by unfold localSlots;split <;> simp [stageSlots,saved]) mem
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨fr,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,slots.drop⟩,slots.value _ _ List.mem_cons_self⟩,?_⟩
  change u1.regs.rax + u1.regs.r15 = _
  rw [val,show u1.regs.r15 = a.b.arena from act.arena,BitVec.add_comm]

end Quic.OnAck.X86_64

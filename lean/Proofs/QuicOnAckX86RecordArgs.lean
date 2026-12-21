import Proofs.QuicOnAckX86CountGuard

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

def retireArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+341,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+346,3,[]⟩,
   ⟨b.entry+349,5,[]⟩,
   ⟨b.entry+354,5,[]⟩]

theorem retireArgsScope (e : Loaded l a) : Scoped os.profile a.b (retireArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 341)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 349)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireArgs (e : Loaded l a) (img : RecordImage a) (rest : Children Cpu)
    (h : Indexed a q k m u z n s 341) (ix : s.regs.rdi = n)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      ((retireArgsLog os.profile a.b).map Observation.step ++ recordRoute rest.Log a .retire) s t ∧
      Active a q t 364 ∧
      Installed os.profile a.b u (bytes t.mem) ((88,(recordInput a.b u n).word)::scanSlots a q k m z n) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+341 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have r0 := at_inst341 (s := u0) e act.frame act.live p0
  let u1 := inst341 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+80,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+346 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u0) (t := u1) (w := n) wr (by
    change u0.mem.writeSize .q (u0.regs.rsp+80) u0.regs.rdi = _
    rw [act.sp,ix];rfl)
  have bank := (h.bank e).push (i := 80) (w := n) g
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem
  have r1 := at_inst346 (s := u1) e fr act.live p1
  let u2 := inst346 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+349 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst349 (s := u2) e fr act.live p2
  let u3 := inst349 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+354 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst354 (s := u3) e fr act.live p3
  let u4 := inst354 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+359 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have ready : Active a q u4 359 :=
    ⟨fr,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩
  have arg : u4.regs.rsi = recordIn os.profile a.b := by
    change s.regs.rsp+80 = _
    rw [act.sp];cases os <;> rfl
  have dest : u4.regs.rdx = recordOut os.profile a.b := by
    change s.regs.rsp+88 = _
    rw [act.sp];cases os <;> rfl
  obtain ⟨t,call,back,slots⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .retire scan ready (by cases os <;> exact bank) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved])
    act.connection arg dest
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3)))) (retireArgsScope e)) call,back,slots⟩

def growthArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+718,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+723,3,[]⟩,
   ⟨b.entry+726,5,[]⟩,
   ⟨b.entry+731,5,[]⟩]

theorem growthArgsScope (e : Loaded l a) : Scoped os.profile a.b (growthArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 718)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 723)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 726)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 731)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthArgs (e : Loaded l a) (img : RecordImage a) (rest : Children Cpu)
    (h : Indexed a q k m u z n s 718) (ix : s.regs.rdi = n)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      ((growthArgsLog os.profile a.b).map Observation.step ++ recordRoute rest.Log a .growth) s t ∧
      Active a q t 741 ∧
      Installed os.profile a.b u (bytes t.mem) ((88,(recordInput a.b u n).word)::scanSlots a q k m z n) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+718 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have r0 := at_inst718 (s := u0) e act.frame act.live p0
  let u1 := inst718 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+80,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+723 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u0) (t := u1) (w := n) wr (by
    change u0.mem.writeSize .q (u0.regs.rsp+80) u0.regs.rdi = _
    rw [act.sp,ix];rfl)
  have bank := (h.bank e).push (i := 80) (w := n) g
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem
  have r1 := at_inst723 (s := u1) e fr act.live p1
  let u2 := inst723 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+726 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst726 (s := u2) e fr act.live p2
  let u3 := inst726 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+731 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst731 (s := u3) e fr act.live p3
  let u4 := inst731 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+736 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have ready : Active a q u4 736 :=
    ⟨fr,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩
  have arg : u4.regs.rsi = recordIn os.profile a.b := by
    change s.regs.rsp+80 = _
    rw [act.sp];cases os <;> rfl
  have dest : u4.regs.rdx = recordOut os.profile a.b := by
    change s.regs.rsp+88 = _
    rw [act.sp];cases os <;> rfl
  obtain ⟨t,call,back,slots⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .growth scan ready (by cases os <;> exact bank) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved])
    act.connection arg dest
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3)))) (growthArgsScope e)) call,back,slots⟩

end Quic.OnAck.X86_64

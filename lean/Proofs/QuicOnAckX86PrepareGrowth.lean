import Proofs.QuicOnAckX86GrowthValues
import Proofs.QuicOnAckX86PrepareDetect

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

structure GrowthRegs (a : Invocation os) (s : Cpu) : Prop where
  conn : s.regs.rdi = (growthPtr a.b)
  sent : s.regs.rsi = (sentPtr os.profile a.b)
  size : s.regs.rdx = (sizePtr os.profile a.b)
  flag : s.regs.rcx = (underusedPtr os.profile a.b)

def prepareGrowthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+782,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+787,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+792,7,[]⟩,
   ⟨b.entry+799,5,[]⟩,
   ⟨b.entry+804,5,[]⟩,
   ⟨b.entry+809,5,[]⟩]

theorem prepareGrowthScope (e : Loaded l a) : Scoped os.profile a.b (prepareGrowthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 782)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 787)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 799)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 809)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem growthFirst {s : Cpu} (h : Active a q s 792) :
    Active a q (inst792 s) 799 ∧ (inst792 s).regs.rdi = growthPtr a.b := by
  have pc : (inst792 s).rip = a.b.entry+799 := by
    change s.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  refine ⟨⟨h.frame,pc,?_,?_,?_,?_,?_,?_,h.live,h.direction,h.ambient⟩,?_⟩
  all_goals simp only [inst792]
  · exact h.sp
  · exact h.arena
  · exact h.ranges
  · exact h.space
  · exact h.count
  · exact h.connection
  rw [h.connection];rfl

theorem prepareGrowth (e : Loaded l a)
    (h : Indexed a q k m u z n s 782)
    (sent : s.regs.rdi = row.time) (size : s.regs.rsi = (row.info &&& 65535)) :
    ∃ t, Path engine os.profile a.b (prepareGrowthLog os.profile a.b) s t ∧
      Active a q t 814 ∧
      Installed os.profile a.b u (bytes t.mem) (growthSlots os.profile row (scanSlots a q k m z n)) ∧
      GrowthRegs a t := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+782 := act.pc
  have wr0 : writes os.profile a.b (cell os.profile a.b 40) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 48) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have sp0 : u0.regs.rsp = a.b.fp os.profile := act.sp
  have r0 := at_inst782 (s := u0) e act.frame act.live p0
  let u1 := inst782 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+40,8)]⟩] u0 u1 at r0
  rw [p0,sp0] at r0
  have p1 : u1.rip = a.b.entry+787 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem0⟩ := store_at e act.frame (s := u0) (t := u1)
      (w := row.time) wr0 (by
    change u0.mem.writeSize .q (u0.regs.rsp+40) s.regs.rdi = _
    rw [sp0,sent];rfl)
  have bank1 := (h.bank e).push g (i := 40) (w := row.time)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem0
  have sp1 : u1.regs.rsp = a.b.fp os.profile := act.sp
  have r1 := at_inst787 (s := u1) e fr1 act.live p1
  let u2 := inst787 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+48,8)]⟩] u1 u2 at r1
  rw [p1,sp1] at r1
  have p2 : u2.rip = a.b.entry+792 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr2,mem1⟩ := store_at e fr1 (s := u1) (t := u2)
      (w := row.info &&& 65535) wr1 (by
    change u1.mem.writeSize .q (u1.regs.rsp+48) s.regs.rsi = _
    rw [sp1,size];rfl)
  have bank2 := bank1.push g (i := 48) (w := row.info &&& 65535)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem1
  have r2 := at_inst792 (s := u2) e fr2 act.live p2
  let u3 := inst792 u2
  change Path engine os.profile a.b [⟨u2.rip,7,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have active2 : Active a q u2 792 :=
    ⟨fr2,p2,act.sp,act.arena,act.ranges,act.space,act.count,act.connection,act.live,act.direction,act.ambient⟩
  obtain ⟨act3,cptr⟩ := growthFirst active2
  have p3 : u3.rip = a.b.entry+799 := act3.pc
  have fixed : Installed os.profile a.b u (bytes u3.mem) (growthSlots os.profile row (scanSlots a q k m z n)) := by
    rw [growthSlots,show detectArgOffset os.profile = 40 by cases os <;> rfl]
    exact bank2
  change Active a q u3 799 at act3
  change u3.regs.rdi = growthPtr a.b at cptr
  clear_value u3
  have r3 := at_inst799 (s := u3) e act3.frame act3.live p3
  let u4 := inst799 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+804 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst804 (s := u4) e act3.frame act3.live p4
  let u5 := inst804 u4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+809 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst809 (s := u5) e act3.frame act3.live p5
  let u6 := inst809 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+814 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨act3.frame,p6,act3.sp,act3.arena,act3.ranges,act3.space,act3.count,
    act3.connection,act3.live,act3.direction,act3.ambient⟩,
    fixed,⟨cptr,?_,?_,?_⟩⟩
  · change u3.regs.rsp+40 = _
    rw [act3.sp];cases os <;> rfl
  · change u3.regs.rsp+48 = _
    rw [act3.sp];cases os <;> rfl
  · change u3.regs.rsp+64 = _
    rw [act3.sp];cases os <;> rfl

end Quic.OnAck.X86_64

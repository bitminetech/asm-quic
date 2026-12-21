import Proofs.QuicOnAckX86DetectGate
import Proofs.QuicOnAckDetectPerm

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

def prepareDetectLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+666,3,[]⟩,
   ⟨b.entry+669,3,[]⟩,
   ⟨b.entry+672,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+677,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+682,3,[]⟩,
   ⟨b.entry+685,5,[]⟩]

theorem prepareDetectScope (e : Loaded l a) : Scoped os.profile a.b (prepareDetectLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 666)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 669)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 677)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 685)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareDetect (e : Loaded l a) (h : Sweep a q k m u z s 666) :
    ∃ t, Path engine os.profile a.b (prepareDetectLog os.profile a.b) s t ∧
      Active a q t 690 ∧
      Installed os.profile a.b u (bytes t.mem) (detectSlots os.profile a.b q.space (localSlots a q k m z)) ∧
      t.regs.rdi = a.b.arena ∧ t.regs.rsi = (detectArg os.profile a.b) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+666 := act.pc
  have sub : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    unfold Buffers.connection;rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have r0 := at_inst666 (s := u0) e act.frame act.live p0
  let u1 := inst666 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+669 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst669 (s := u1) e act.frame act.live p1
  let u2 := inst669 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+672 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have conn : u2.regs.rax = BitVec.ofNat 64 a.b.conn := by
    change s.regs.rbx-s.regs.r15 = _
    rw [act.connection,act.arena,sub]
  have wr0 : writes os.profile a.b (cell os.profile a.b 40) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 48) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have sp2 : u2.regs.rsp = a.b.fp os.profile := act.sp
  have r2 := at_inst672 (s := u2) e act.frame act.live p2
  let u3 := inst672 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+40,8)]⟩] u2 u3 at r2
  rw [p2,sp2] at r2
  have p3 : u3.rip = a.b.entry+677 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem2⟩ := store_at e act.frame (s := u2) (t := u3)
      (w := BitVec.ofNat 64 a.b.conn) wr0 (by
    change u2.mem.writeSize .q (u2.regs.rsp+40) u2.regs.rax = _
    rw [sp2,conn];rfl)
  have bank1 := h.bank.push g (i := 40) (w := BitVec.ofNat 64 a.b.conn)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,saved]) mem2
  have sp3 : u3.regs.rsp = a.b.fp os.profile := act.sp
  have r3 := at_inst677 (s := u3) e fr1 act.live p3
  let u4 := inst677 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,u3.regs.rsp+48,8)]⟩] u3 u4 at r3
  rw [p3,sp3] at r3
  have p4 : u4.rip = a.b.entry+682 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨fr2,mem3⟩ := store_at e fr1 (s := u3) (t := u4)
      (w := q.space) wr1 (by
    change u3.mem.writeSize .q (u3.regs.rsp+48) s.regs.rbp = _
    rw [sp3,act.space];rfl)
  have bank2 := bank1.push g (i := 48) (w := q.space)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,saved]) mem3
  have r4 := at_inst682 (s := u4) e fr2 act.live p4
  let u5 := inst682 u4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+685 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst685 (s := u5) e fr2 act.live p5
  let u6 := inst685 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+690 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨fr2,p6,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,
    ?_,act.arena,?_⟩
  · cases os <;> exact bank2
  · change s.regs.rsp+40 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.X86_64

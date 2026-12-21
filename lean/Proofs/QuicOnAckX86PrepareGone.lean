import Proofs.QuicOnAckX86RetireOffsets
import Proofs.QuicOnAckGoneArgs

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

def prepareGoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+522,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+527,5,[(.write,cell p b 88,8)]⟩,
   ⟨b.entry+532,9,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+541,3,[]⟩,
   ⟨b.entry+544,5,[]⟩]

theorem prepareGoneScope (e : Loaded l a) : Scoped os.profile a.b (prepareGoneLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 522)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 527)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 88,8)) (.inr (g.frameWord (off := 88) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 541)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 544)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareGone (e : Loaded l a) (h : Indexed a q k m u z n s 522)
    (conn : s.regs.rcx = (BitVec.ofNat 64 a.b.conn))
    (ptr : s.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (prepareGoneLog os.profile a.b) s t ∧
      Active a q t 549 ∧
      Installed os.profile a.b u (bytes t.mem) (goneSlots os.profile a.b v (scanSlots a q k m z n)) ∧
      t.regs.rdi = a.b.arena ∧ t.regs.rsi = (recordIn os.profile a.b) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+522 := act.pc
  have wr0 : writes os.profile a.b (cell os.profile a.b 80) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 88) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr2 : writes os.profile a.b (cell os.profile a.b 96) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have sp0 : u0.regs.rsp = a.b.fp os.profile := act.sp
  have r0 := at_inst522 (s := u0) e act.frame act.live p0
  let u1 := inst522 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+80,8)]⟩] u0 u1 at r0
  rw [p0,sp0] at r0
  have p1 : u1.rip = a.b.entry+527 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem0⟩ := store_at e act.frame (s := u0) (t := u1) (w := BitVec.ofNat 64 a.b.conn) wr0 (by
    change u0.mem.writeSize .q (u0.regs.rsp+80) s.regs.rcx = _
    rw [sp0,conn];rfl)
  have bank1 := (h.bank e).push g (i := 80) (w := BitVec.ofNat 64 a.b.conn)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem0
  have sp1 : u1.regs.rsp = a.b.fp os.profile := act.sp
  have r1 := at_inst527 (s := u1) e fr1 act.live p1
  let u2 := inst527 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+88,8)]⟩] u1 u2 at r1
  rw [p1,sp1] at r1
  have p2 : u2.rip = a.b.entry+532 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr2,mem1⟩ := store_at e fr1 (s := u1) (t := u2) (w := v) wr1 (by
    change u1.mem.writeSize .q (u1.regs.rsp+88) s.regs.rax = _
    rw [sp1,ptr];rfl)
  have bank2 := bank1.push g (i := 88) (w := v)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem1
  have sp2 : u2.regs.rsp = a.b.fp os.profile := act.sp
  have r2 := at_inst532 (s := u2) e fr2 act.live p2
  let u3 := inst532 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,9,[(.write,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,sp2] at r2
  have p3 : u3.rip = a.b.entry+541 := by
    change u2.rip+9 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨fr3,mem2⟩ := store_at e fr2 (s := u2) (t := u3) (w := 1) wr2 (by
    change u2.mem.writeSize .q (u2.regs.rsp+96) 1 = _
    rw [sp2];rfl)
  have bank3 := bank2.push g (i := 96) (w := 1)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,saved]) mem2
  have r3 := at_inst541 (s := u3) e fr3 act.live p3
  let u4 := inst541 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+544 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst544 (s := u4) e fr3 act.live p4
  let u5 := inst544 u4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+549 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr3,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,
    ?_,act.arena,?_⟩
  · cases os <;> exact bank3
  · change s.regs.rsp+80 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.X86_64

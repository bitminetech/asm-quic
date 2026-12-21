import Proofs.QuicFrameAckX86EcnTest
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86EcnSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def ecnPrepLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+617,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+625,5,[]⟩,
   ⟨b.entry+630,3,[]⟩,
   ⟨b.entry+633,3,[(.write,cell os.profile b 32,8)]⟩,
   ⟨b.entry+636,3,[]⟩,
   ⟨b.entry+639,4,[(.write,cell os.profile b 40,8)]⟩,
   ⟨b.entry+643,5,[]⟩]

theorem ecnPrepScope (e : Loaded l a) : Scoped os.profile a.b (ecnPrepLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 617)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 625)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 630)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 633)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 639)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (.inr (.inr (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 643)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ecnPrep (e : Loaded l a) {q : Input} {u0 : Cpu} {m : Bytes}
    {ys : Slots} {i prior index : Nat}
    (act : Active a q u0 617)
    (bank : Working os.profile a.b m (bytes u0.mem) (loopSlots a 0 prior index) ys)
    (cursor : u0.regs.rbp = a.b.packet + BitVec.ofNat 64 i)
    (stop : u0.regs.r12 = packetEnd a.b) :
    ∃ t, Path engine os.profile a.b (ecnPrepLog os a.b) u0 t ∧
      Active a q t 648 ∧
      Working os.profile a.b m (bytes t.mem)
        ((40,BitVec.ofNat 64 a.b.stop)::(32,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys ∧
      t.regs.rdi = a.b.packet ∧
      t.regs.rsi = cell os.profile a.b 32 ∧
      t.regs.rdx = cell os.profile a.b 48 := by
  have g := e.geometry
  have p0 := act.pc
  have pkt : wordAt (bytes u0.mem) (cell os.profile a.b 152) = a.b.packet :=
    bank.bank.value 152 _ (by simp [loopSlots,held])
  have loc0 : u0.regs.rsp+152 = cell os.profile a.b 152 := by
    exact congrArg (fun y : Address => y+152) act.sp
  let u1 := inst617 u0
  have r0 := at_inst617 (s := u0) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+617,8,[(.read,u0.regs.rsp+152,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have loaded : u1.regs.rdi = a.b.packet := by
    change u0.mem.readSize .q (u0.regs.rsp+152) = _
    rw [loc0,read_word _ _ (g.frameFit (d := 152) (by cases os <;> decide)),pkt]
  have p1 : u1.rip = a.b.entry+625 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst625 u1
  have r1 := at_inst625 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+630 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst630 u2
  have r2 := at_inst630 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  have p3 : u3.rip = a.b.entry+633 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rsi = cell os.profile a.b 32 := by
    exact congrArg (fun y : Address => y+32) act.sp
  have lo : u3.regs.rbp = BitVec.ofNat 64 i := by
    change u0.regs.rbp - u1.regs.rdi = _
    rw [cursor,loaded,BitVec.add_comm,BitVec.add_sub_cancel]
  let u4 := inst633 u3
  have r3 := at_inst633 (s := u3) e act.frame act.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
  change Path engine os.profile a.b [⟨a.b.entry+633,3,[(.write,u3.regs.rsi,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  obtain ⟨f32,m32⟩ := store_at (s := u3) (t := u4) (x := cell os.profile a.b 32) (w := BitVec.ofNat 64 i)
    e act.frame (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))))) (by rw [← loc3,← lo];rfl)
  have b32 := bank.stackWrite g (i := 32) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m32
  have p4 : u4.rip = a.b.entry+636 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst636 u4
  have r4 := at_inst636 (s := u4) e f32 act.live p4
  simp only [observe,p4] at r4
  have p5 : u5.rip = a.b.entry+639 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.regs.rsi+8 = cell os.profile a.b 40 := by
    change u0.regs.rsp+32+8 = _
    rw [act.sp,BitVec.add_assoc];rfl
  have hi : u5.regs.r12 = BitVec.ofNat 64 a.b.stop := by
    change u0.regs.r12 - u1.regs.rdi = _
    rw [stop,packetEnd,loaded,BitVec.add_comm,BitVec.add_sub_cancel]
  let u6 := inst639 u5
  have r5 := at_inst639 (s := u5) e f32 act.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get,p5] at r5
  change Path engine os.profile a.b [⟨a.b.entry+639,4,[(.write,u5.regs.rsi+8,8)]⟩] u5 u6 at r5
  rw [loc5] at r5
  obtain ⟨f40,m40⟩ := store_at (s := u5) (t := u6) (x := cell os.profile a.b 40) (w := BitVec.ofNat 64 a.b.stop)
    e f32 (.inr (.inr (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))) (by rw [← loc5,← hi];rfl)
  have b40 := b32.stackWrite g (i := 40) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m40
  have p6 : u6.rip = a.b.entry+643 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst643 u6
  have r6 := at_inst643 (s := u6) e f40 act.live p6
  simp only [observe,p6] at r6
  have p7 : u7.rip = a.b.entry+648 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨f40,p7,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,b40,loaded,
    congrArg (fun y : Address => y+32) act.sp,
    congrArg (fun y : Address => y+48) act.sp⟩

end Quic.FrameAck.X86_64

import Proofs.QuicFrameAckParsed
import Proofs.QuicFrameAckX86ThroughEcn
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PublishSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 600000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def issueLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+671,5,[]⟩,
   ⟨b.entry+676,3,[]⟩,
   ⟨b.entry+679,3,[]⟩,
   ⟨b.entry+682,3,[(.write,cell os.profile b 112,8)]⟩,
   ⟨b.entry+685,4,[(.write,cell os.profile b 120,8)]⟩,
   ⟨b.entry+689,5,[(.read,cell os.profile b 24,8)]⟩,
   ⟨b.entry+694,4,[(.write,cell os.profile b 128,8)]⟩,
   ⟨b.entry+698,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+702,4,[(.write,cell os.profile b 136,8)]⟩,
   ⟨b.entry+706,3,[]⟩,
   ⟨b.entry+709,4,[(.read,cell os.profile b 0,8)]⟩]

theorem issueScope (e : Loaded l a) : Scoped os.profile a.b (issueLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 671)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 679)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (.inr (.inr (.inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 685)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 120,8)) (.inr (.inr (.inr (g.frameWord (off := 120) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 689)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 694)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 128,8)) (.inr (.inr (.inr (g.frameWord (off := 128) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 698)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 702)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 136,8)) (.inr (.inr (.inr (g.frameWord (off := 136) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 709)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

theorem issue (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : Cpu}
    (h : Publish a x delay prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (issueLog os a.b) u0 t ∧
      Active a x.q t 713 ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        (ackWords os.profile a.b (parsed x delay rs) ++ loopSlots a 0 prior rs.length)
        (rows (parsed x delay rs).ranges.reverse ++ retained x delay) ∧
      t.regs.rbp = pointer a.b x wire ∧
      t.regs.rdi = a.b.arena ∧
      t.regs.rsi = cell os.profile a.b (ackAt os.profile) ∧
      t.regs.rdx = a.b.work+128 := by
  have g := e.geometry
  have act := h.active
  have bank := h.bank
  have p0 := act.pc
  have offset : ackAt os.profile = 112 := by cases os <;> rfl
  have conn : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [offset]
  let u1 := inst671 u0
  have r0 := at_inst671 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+676 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have arg : u1.regs.rsi = cell os.profile a.b 112 := congrArg (fun y : Address => y+112) act.sp
  let u2 := inst676 u1
  have r1 := at_inst676 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+679 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst679 u2
  have r2 := at_inst679 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  have p3 : u3.rip = a.b.entry+682 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have idword : u3.regs.rax = BitVec.ofNat 64 a.b.conn := by
    change u0.regs.rbx-u0.regs.r15 = _
    rw [act.connection,act.arena,conn]
  have loc3 : u3.regs.rsi = cell os.profile a.b 112 := arg
  let u4 := inst682 u3
  have r3 := at_inst682 (s := u3) e act.frame act.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
  change Path engine os.profile a.b [⟨a.b.entry+682,3,[(.write,u3.regs.rsi,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  obtain ⟨f0,m0⟩ := store_at (s := u3) (t := u4)
    (x := cell os.profile a.b 112) (w := BitVec.ofNat 64 a.b.conn) e act.frame (.inr (.inr (.inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))))
    (by rw [← loc3,← idword] <;> rfl)
  have b0 := bank.stackWrite g (i := 112) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m0
  have p4 : u4.rip = a.b.entry+685 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : u4.regs.rsi+8 = cell os.profile a.b 120 := by
    change u0.regs.rsp+112+8 = _
    rw [act.sp,BitVec.add_assoc];rfl
  let u5 := inst685 u4
  have r4 := at_inst685 (s := u4) e f0 act.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get,p4] at r4
  change Path engine os.profile a.b [⟨a.b.entry+685,4,[(.write,u4.regs.rsi+8,8)]⟩] u4 u5 at r4
  rw [loc4] at r4
  obtain ⟨f1,m1⟩ := store_at (s := u4) (t := u5)
    (x := cell os.profile a.b 120) (w := x.q.space) e f0 (.inr (.inr (.inr (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))
    (by rw [← loc4,← act.space] <;> rfl)
  have b1 := b0.stackWrite g (i := 120) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m1
  have p5 : u5.rip = a.b.entry+689 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have act5 : Active a x.q u5 689 :=
    ⟨f1,p5,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  have cur5 : u5.regs.rbp = pointer a.b x wire := h.cursor
  have arg5 : u5.regs.rsi = cell os.profile a.b 112 := arg
  clear_value u5
  have loc5 : u5.regs.rsp+24 = cell os.profile a.b 24 := congrArg (fun y : Address => y+24) act5.sp
  let u6 := inst689 u5
  have r5 := at_inst689 (s := u5) e f1 act5.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get,p5] at r5
  change Path engine os.profile a.b [⟨a.b.entry+689,5,[(.read,u5.regs.rsp+24,8)]⟩] u5 u6 at r5
  rw [loc5] at r5
  have num : u6.regs.rax = BitVec.ofNat 64 rs.length := by
    change u5.mem.readSize .q (u5.regs.rsp+24) = _
    rw [loc5,read_word _ _ (g.frameFit (d := 24) (by cases os <;> decide))]
    exact b1.bank.value 24 _ (by simp [loopSlots,held])
  have p6 : u6.rip = a.b.entry+694 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have loc6 : u6.regs.rsi+16 = cell os.profile a.b 128 := by
    change u5.regs.rsi+16 = _
    rw [arg5,cell,BitVec.add_assoc];rfl
  let u7 := inst694 u6
  have r6 := at_inst694 (s := u6) e f1 act5.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get,p6] at r6
  change Path engine os.profile a.b [⟨a.b.entry+694,4,[(.write,u6.regs.rsi+16,8)]⟩] u6 u7 at r6
  rw [loc6] at r6
  obtain ⟨f2,m2⟩ := store_at (s := u6) (t := u7)
    (x := cell os.profile a.b 128) (w := BitVec.ofNat 64 rs.length) e f1 (.inr (.inr (.inr (g.frameWord (off := 128) (by cases os <;> decide) (by decide)))))
    (by rw [← loc6,← num] <;> rfl)
  have b2 := b1.stackWrite g (i := 128) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m2
  have p7 : u7.rip = a.b.entry+698 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have act7 : Active a x.q u7 698 :=
    ⟨f2,p7,act5.sp,act5.arena,act5.work,act5.space,act5.connection,act5.live,act5.direction,act5.ambient⟩
  have cur7 : u7.regs.rbp = pointer a.b x wire := cur5
  have arg7 : u7.regs.rsi = cell os.profile a.b 112 := arg5
  clear_value u7
  have loc7 : u7.regs.r14+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act7.work
  let u8 := inst698 u7
  have r7 := at_inst698 (s := u7) e f2 act7.live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get,p7] at r7
  change Path engine os.profile a.b [⟨a.b.entry+698,4,[(.read,u7.regs.r14+88,8)]⟩] u7 u8 at r7
  rw [loc7] at r7
  have delayWord : u8.regs.rax = BitVec.ofNat 64 (delayMicros delay x.exponent.toNat) := by
    change u7.mem.readSize .q (u7.regs.r14+88) = _
    rw [loc7,read_word _ _ (g.workFit (d := 88) (by decide))]
    exact b2.work.value 88 _ (by simp [retained])
  have p8 : u8.rip = a.b.entry+702 := by
    change u7.rip+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have loc8 : u8.regs.rsi+24 = cell os.profile a.b 136 := by
    change u7.regs.rsi+24 = _
    rw [arg7,cell,BitVec.add_assoc];rfl
  let u9 := inst702 u8
  have r8 := at_inst702 (s := u8) e f2 act7.live p8
  simp [observe,Ea.addr,Ea.offset,Regs.get,p8] at r8
  change Path engine os.profile a.b [⟨a.b.entry+702,4,[(.write,u8.regs.rsi+24,8)]⟩] u8 u9 at r8
  rw [loc8] at r8
  obtain ⟨f3,m3⟩ := store_at (s := u8) (t := u9)
    (x := cell os.profile a.b 136) (w := BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) e f2 (.inr (.inr (.inr (g.frameWord (off := 136) (by cases os <;> decide) (by decide)))))
    (by rw [← loc8,← delayWord] <;> rfl)
  have b3 := b2.stackWrite g (i := 136) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m3
  have p9 : u9.rip = a.b.entry+706 := by
    change u8.rip+4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst706 u9
  have r9 := at_inst706 (s := u9) e f3 act7.live p9
  simp only [observe,p9] at r9
  have p10 : u10.rip = a.b.entry+709 := by
    change u9.rip+3 = _
    rw [p9,BitVec.add_assoc];rfl
  have loc10 : u10.regs.rsp = cell os.profile a.b 0 := by simpa [cell] using act7.sp
  let u11 := inst709 u10
  have r10 := at_inst709 (s := u10) e f3 act7.live p10
  simp [observe,Ea.addr,Ea.offset,Regs.get,p10] at r10
  change Path engine os.profile a.b [⟨a.b.entry+709,4,[(.read,u10.regs.rsp,8)]⟩] u10 u11 at r10
  rw [loc10] at r10
  have array : u11.regs.rdx = a.b.work+128 := by
    change u10.mem.readSize .q (u10.regs.rsp) = _
    rw [loc10,read_word _ _ (g.frameFit (d := 0) (by cases os <;> decide))]
    exact b3.bank.value 0 _ (by simp [loopSlots,held])
  have p11 : u11.rip = a.b.entry+713 := by
    change u10.rip+4 = _
    rw [p10,BitVec.add_assoc];rfl
  exact ⟨u11,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10)))))))))),
    ⟨f3,p11,act7.sp,act7.arena,act7.work,act7.space,act7.connection,act7.live,act7.direction,act7.ambient⟩,ackStorage offset b3,cur7,act7.arena,arg7,array⟩

end Quic.FrameAck.X86_64

import Proofs.QuicFrameAckParsed
import Proofs.QuicFrameAckARM64ThroughEcn
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PublishSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def issueLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+552,4,[]⟩,
   ⟨b.entry+556,4,[]⟩,
   ⟨b.entry+560,4,[(.write,cell os.profile b 176,16)]⟩,
   ⟨b.entry+564,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+568,4,[(.write,cell os.profile b 192,16)]⟩,
   ⟨b.entry+572,4,[]⟩,
   ⟨b.entry+576,4,[]⟩]

theorem issueScope (e : Loaded l a) : Scoped os.profile a.b (issueLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 552)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 176,16)) (.inr (.inr (.inr (g.frameWord (off := 176) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 192,16)) (.inr (.inr (.inr (g.frameWord (off := 192) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem issue (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : Arm64.State}
    (h : Publish a x delay prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (issueLog os a.b) u0 t ∧
      Active a x.q t 580 ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        (ackWords os.profile a.b (parsed x delay rs) ++ loopSlots a 0 prior rs.length)
        (rows (parsed x delay rs).ranges.reverse ++ retained x delay) ∧
      reg t 20 = pointer a.b x wire ∧
      reg t 0 = a.b.arena ∧
      reg t 1 = cell os.profile a.b (ackAt os.profile) ∧
      reg t 2 = a.b.work+128 := by
  have g := e.geometry
  have act := h.active
  have bank := h.bank
  have p0 := act.pc
  have offset : ackAt os.profile = 176 := by cases os <;> rfl
  have conn : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [offset]
  let u1 := inst552 u0
  have r0 := at_inst552 (s := u0) e act.frame act.live p0
  have p1 : u1.pc = a.b.entry+556 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have arg : reg u1 1 = cell os.profile a.b 176 := congrArg (fun y : Address => y+176) act.sp
  let u2 := inst556 u1
  have r1 := at_inst556 (s := u1) e act.frame act.live p1
  have p2 : u2.pc = a.b.entry+560 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have idword : reg u2 9 = BitVec.ofNat 64 a.b.conn := by
    change reg u0 19 - reg u0 27 = _
    rw [act.connection,act.arena,conn]
  have loc2 : reg u2 1 = cell os.profile a.b 176 := arg
  have locH2 : reg u2 1+0+8 = cell os.profile a.b 184 := by
    change u0.sp+176+0+8 = _
    rw [act.sp];simp only [BitVec.add_assoc];rfl
  let u3 := inst560 u2
  have r2 := at_inst560 (s := u2) e act.frame act.live p2
    (Framed.write (s := u2) e act.frame _ _ (by rw [loc2];exact (.inr (.inr (.inr (g.frameWord (off := 176) (by cases os <;> decide) (by decide)))))))
    (Framed.write (s := u2) e act.frame _ _ (by rw [locH2];exact (.inr (.inr (.inr (g.frameWord (off := 184) (by cases os <;> decide) (by decide)))))))
  change Path engine os.profile a.b [⟨a.b.entry+560,4,[(.write,reg u2 1,16)]⟩] u2 u3 at r2
  rw [loc2] at r2
  let mid2 := {u2 with mem := u2.mem.write64 (reg u2 1) (reg u2 9)}
  obtain ⟨f0,m0⟩ := store_at (s := u2) (t := mid2)
    (x := cell os.profile a.b 176) (w := BitVec.ofNat 64 a.b.conn) e act.frame (.inr (.inr (.inr (g.frameWord (off := 176) (by cases os <;> decide) (by decide)))))
    (by rw [← loc2,← idword] <;> rfl)
  have b0 := bank.stackWrite g (i := 176) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m0
  obtain ⟨f1,m1⟩ := store_at (s := mid2) (t := u3)
    (x := cell os.profile a.b 184) (w := x.q.space) e f0 (.inr (.inr (.inr (g.frameWord (off := 184) (by cases os <;> decide) (by decide)))))
    (by rw [← locH2,← act.space] <;> rfl)
  have b1 := b0.stackWrite g (i := 184) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m1
  have p3 : u3.pc = a.b.entry+564 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : reg u3 28+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act.work
  let u4 := inst564 u3
  have r3 := at_inst564 (s := u3) e f1 act.live p3
    (Framed.read (s := u3) e f1 _ _ (by rw [loc3];exact (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+564,4,[(.read,reg u3 28+88,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  have delayWord : reg u4 10 = BitVec.ofNat 64 (delayMicros delay x.exponent.toNat) := by
    change u3.mem.read64 (reg u3 28+88) = _
    rw [loc3,read_word _ _ (g.workFit (d := 88) (by decide))]
    exact b1.work.value 88 _ (by simp [retained])
  have p4 : u4.pc = a.b.entry+568 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : reg u4 1+16 = cell os.profile a.b 192 := by
    change u0.sp+176+16 = _
    rw [act.sp,BitVec.add_assoc];rfl
  have locH4 : reg u4 1+16+8 = cell os.profile a.b 200 := by
    change u0.sp+176+16+8 = _
    rw [act.sp];simp only [BitVec.add_assoc];rfl
  let u5 := inst568 u4
  have r4 := at_inst568 (s := u4) e f1 act.live p4
    (Framed.write (s := u4) e f1 _ _ (by rw [loc4];exact (.inr (.inr (.inr (g.frameWord (off := 192) (by cases os <;> decide) (by decide)))))))
    (Framed.write (s := u4) e f1 _ _ (by rw [locH4];exact (.inr (.inr (.inr (g.frameWord (off := 200) (by cases os <;> decide) (by decide)))))))
  change Path engine os.profile a.b [⟨a.b.entry+568,4,[(.write,reg u4 1+16,16)]⟩] u4 u5 at r4
  rw [loc4] at r4
  let mid4 := {u4 with mem := u4.mem.write64 (reg u4 1+16) (reg u4 26)}
  obtain ⟨f2,m2⟩ := store_at (s := u4) (t := mid4)
    (x := cell os.profile a.b 192) (w := BitVec.ofNat 64 rs.length) e f1 (.inr (.inr (.inr (g.frameWord (off := 192) (by cases os <;> decide) (by decide)))))
    (by rw [← loc4,← h.count] <;> rfl)
  have b2 := b1.stackWrite g (i := 192) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m2
  obtain ⟨f3,m3⟩ := store_at (s := mid4) (t := u5)
    (x := cell os.profile a.b 200) (w := BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)) e f2 (.inr (.inr (.inr (g.frameWord (off := 200) (by cases os <;> decide) (by decide)))))
    (by rw [← locH4,← delayWord] <;> rfl)
  have b3 := b2.stackWrite g (i := 200) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m3
  have p5 : u5.pc = a.b.entry+572 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst572 u5
  have r5 := at_inst572 (s := u5) e f3 act.live p5
  have p6 : u6.pc = a.b.entry+576 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst576 u6
  have r6 := at_inst576 (s := u6) e f3 act.live p6
  have p7 : u7.pc = a.b.entry+580 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨f3,p7,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,ackStorage offset b3,h.cursor,act.arena,arg,act.ranges⟩

end Quic.FrameAck.ARM64

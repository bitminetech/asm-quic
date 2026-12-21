import Proofs.QuicFrameAckARM64EcnTest
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64EcnSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def ecnPrepLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+508,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+512,4,[]⟩,
   ⟨b.entry+516,4,[]⟩,
   ⟨b.entry+520,4,[(.write,cell os.profile b 96,16)]⟩,
   ⟨b.entry+524,4,[]⟩,
   ⟨b.entry+528,4,[]⟩]

theorem ecnPrepScope (e : Loaded l a) : Scoped os.profile a.b (ecnPrepLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 216,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,16)) (.inr (.inr (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ecnPrep (e : Loaded l a) {q : Input} {u0 : Arm64.State} {m : Bytes}
    {ys : Slots} {i prior index : Nat}
    (act : Active a q u0 508)
    (bank : Working os.profile a.b m (bytes u0.mem) (loopSlots a 0 prior index) ys)
    (cursor : reg u0 20 = a.b.packet + BitVec.ofNat 64 i)
    (stop : reg u0 21 = packetEnd a.b)
    (count : reg u0 26 = BitVec.ofNat 64 index) :
    ∃ t, Path engine os.profile a.b (ecnPrepLog os a.b) u0 t ∧
      Active a q t 532 ∧
      Working os.profile a.b m (bytes t.mem)
        ((104,BitVec.ofNat 64 a.b.stop)::(96,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys ∧
      reg t 0 = a.b.packet ∧
      reg t 1 = cell os.profile a.b 96 ∧
      reg t 2 = cell os.profile a.b 112 ∧
      reg t 26 = BitVec.ofNat 64 index := by
  have g := e.geometry
  have p0 := act.pc
  have pkt : wordAt (bytes u0.mem) (cell os.profile a.b 216) = a.b.packet :=
    bank.bank.value 216 _ (by simp [loopSlots,held])
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc0 : u0.sp+216 = cell os.profile a.b 216 := by
    exact congrArg (fun y : Address => y+216) act.sp
  let u1 := inst508 u0
  have r0 := at_inst508 (s := u0) e act.frame act.live p0 al
    (Framed.read (s := u0) e act.frame _ _ (by rw [loc0];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+508,4,[(.read,u0.sp+216,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have loaded : reg u1 0 = a.b.packet := by
    change u0.mem.read64 (u0.sp+216) = _
    rw [loc0,read_word _ _ (g.frameFit (d := 216) (by cases os <;> decide)),pkt]
  have p1 : u1.pc = a.b.entry+512 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst512 u1
  have r1 := at_inst512 (s := u1) e act.frame act.live p1
  have p2 : u2.pc = a.b.entry+516 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst516 u2
  have r2 := at_inst516 (s := u2) e act.frame act.live p2
  have p3 : u3.pc = a.b.entry+520 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.sp+96 = cell os.profile a.b 96 := by
    exact congrArg (fun y : Address => y+96) act.sp
  have other : u3.sp+96+8 = cell os.profile a.b 104 := by
    rw [BitVec.add_assoc];exact congrArg (fun y : Address => y+104) act.sp
  have lo : reg u3 9 = BitVec.ofNat 64 i := by
    change reg u0 20 - reg u1 0 = _
    rw [cursor,loaded,BitVec.add_comm,BitVec.add_sub_cancel]
  have hi : reg u3 10 = BitVec.ofNat 64 a.b.stop := by
    change reg u0 21 - reg u1 0 = _
    rw [stop,packetEnd,loaded,BitVec.add_comm,BitVec.add_sub_cancel]
  let u4 := inst520 u3
  have r3 := at_inst520 (s := u3) e act.frame act.live p3 al
    (Framed.write (s := u3) e act.frame _ _ (by rw [loc3];exact (.inr (.inr (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide)))))))
    (Framed.write (s := u3) e act.frame _ _ (by rw [other];exact (.inr (.inr (.inr (g.frameWord (off := 104) (by cases os <;> decide) (by decide)))))))
  change Path engine os.profile a.b [⟨a.b.entry+520,4,[(.write,u3.sp+96,16)]⟩] u3 u4 at r3
  rw [loc3] at r3
  let mid := {u3 with mem := u3.mem.write64 (u3.sp+96) (reg u3 9)}
  obtain ⟨f96,m96⟩ := store_at (s := u3) (t := mid) (x := cell os.profile a.b 96) (w := BitVec.ofNat 64 i)
    e act.frame (.inr (.inr (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) (by rw [← loc3,← lo])
  have b96 := bank.stackWrite g (i := 96) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m96
  obtain ⟨f104,m104⟩ := store_at (s := mid) (t := u4) (x := cell os.profile a.b 104) (w := BitVec.ofNat 64 a.b.stop)
    e f96 (.inr (.inr (.inr (g.frameWord (off := 104) (by cases os <;> decide) (by decide))))) (by rw [← other,← hi];rfl)
  have b104 := b96.stackWrite g (i := 104) (by cases os <;> decide)
    (by simp [loopSlots,held,saved]) m104
  have p4 : u4.pc = a.b.entry+524 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst524 u4
  have r4 := at_inst524 (s := u4) e f104 act.live p4
  have p5 : u5.pc = a.b.entry+528 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst528 u5
  have r5 := at_inst528 (s := u5) e f104 act.live p5
  have p6 : u6.pc = a.b.entry+532 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨f104,p6,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,b104,loaded,
    congrArg (fun y : Address => y+96) act.sp,
    congrArg (fun y : Address => y+112) act.sp,count⟩

end Quic.FrameAck.ARM64

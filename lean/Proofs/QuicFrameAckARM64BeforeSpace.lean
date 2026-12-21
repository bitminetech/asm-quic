import Proofs.QuicFrameAckARM64SpaceBack
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64DelaySites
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

def beforeSpaceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+88,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+92,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+96,4,[]⟩,
   ⟨b.entry+100,4,[]⟩,
   ⟨b.entry+104,4,[(.write,cell os.profile b 160,8)]⟩,
   ⟨b.entry+108,4,[]⟩,
   ⟨b.entry+112,4,[]⟩]

theorem beforeSpaceScope (e : Loaded l a) : Scoped os.profile a.b (beforeSpaceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 216,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 160,8)) (.inr (.inr (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem beforeSpace (e : Loaded l a) {u0 : Arm64.State} {m : Bytes} {q : Input} {k : SpaceID}
    {next : Address} {ys : Slots} (act : Active a q u0 88) (id : q.space = k.value)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ((88,next)::ys)) :
    ∃ t, Path engine os.profile a.b (beforeSpaceLog os a.b) u0 t ∧
      Active a q t (callOffset k.call) ∧
      Working os.profile a.b m (bytes t.mem) (spaceSlots (os := os) (held a) k) ((88,next)::ys) ∧
      reg t 0 = spaceIn os.profile a.b ∧ reg t 1 = spaceOut os.profile a.b ∧
      reg t 20 = a.b.packet + next ∧ reg t 21 = reg u0 21 := by
  have g := e.geometry
  have pkt : wordAt (bytes u0.mem) (cell os.profile a.b 216) = a.b.packet :=
    bank.bank.value _ _ (by simp [held])
  have pos : wordAt (bytes u0.mem) (workAt a.b 88) = next := bank.work.value _ _ List.mem_cons_self
  have key := act.space.trans id
  have p0 := act.pc
  have live := act.live
  have sp := act.sp
  have f0 := act.frame
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp];exact g.fp_aligned
  have loc0 : u0.sp+216 = cell os.profile a.b 216 := congrArg (fun y : Address => y+216) sp
  have val0 : u0.mem.read64 (u0.sp+216) = a.b.packet := by
    rw [loc0,read_word _ _ (g.frameFit (d := 216) (by cases os <;> decide))]
    exact pkt
  have r0 := at_inst88 (s := u0) e f0 live p0 al
    (Framed.read (s := u0) e f0 _ _ (by rw [loc0];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide))))))))
  let u1 := inst88 u0
  change Path engine os.profile a.b [⟨a.b.entry+88,4,[(.read,u0.sp+216,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have p1 : u1.pc = a.b.entry+92 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : reg u1 28+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act.work
  have val1 : u1.mem.read64 (reg u1 28+88) = next := by
    rw [loc1,read_word _ _ (g.workFit (d := 88) (by decide))]
    exact pos
  have r1 := at_inst92 (s := u1) e f0 live p1
    (Framed.read (s := u1) e f0 _ _ (by rw [loc1];exact (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))))))
  let u2 := inst92 u1
  change Path engine os.profile a.b [⟨a.b.entry+92,4,[(.read,reg u1 28+88,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  have p2 : u2.pc = a.b.entry+96 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst96 (s := u2) e f0 live p2
  let u3 := inst96 u2
  change Path engine os.profile a.b [⟨a.b.entry+96,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+100 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst100 (s := u3) e f0 live p3
  let u4 := inst100 u3
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+104 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : u4.sp+160 = cell os.profile a.b 160 := congrArg (fun y : Address => y+160) sp
  have r4 := at_inst104 (s := u4) e f0 live p4 al
    (Framed.write (s := u4) e f0 _ _ (by rw [loc4];exact (.inr (.inr (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide)))))))
  let u5 := inst104 u4
  change Path engine os.profile a.b [⟨a.b.entry+104,4,[(.write,u4.sp+160,8)]⟩] u4 u5 at r4
  rw [loc4] at r4
  have p5 : u5.pc = a.b.entry+108 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have src : reg u4 1 = k.value := key
  obtain ⟨f1,mem⟩ := store_at (s := u4) e f0 (t := u5) (w := k.value)
    (x := cell os.profile a.b 160) (.inr (.inr (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))))) (by rw [← loc4,← src];rfl)
  have bank1 := bank.stackWrite g (i := 160) (by cases os <;> decide) (by simp [held,saved]) mem
  have r5 := at_inst108 (s := u5) e f1 live p5
  let u6 := inst108 u5
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+112 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst112 (s := u6) e f1 live p6
  let u7 := inst112 u6
  change Path engine os.profile a.b [⟨a.b.entry+112,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+116 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have arg : reg u7 0 = spaceIn os.profile a.b := by
    change u0.sp+160 = _
    rw [sp];cases os <;> rfl
  have dst : reg u7 1 = spaceOut os.profile a.b := by
    change u0.sp+168 = _
    rw [sp];cases os <;> rfl
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨f1,p7,sp,act.arena,act.work,act.space,act.connection,act.ranges,live,act.vectors,act.platform⟩,
    (by cases os <;> exact bank1),arg,dst,((congrArg (fun z : Address => z + _) val0).trans (congrArg (fun z : Address => a.b.packet + z) val1)),rfl⟩

end Quic.FrameAck.ARM64

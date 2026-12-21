import Proofs.QuicFrameAckX86SpaceBack
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86DelaySites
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

def beforeSpaceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+108,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+116,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+120,3,[]⟩,
   ⟨b.entry+123,5,[(.write,cell os.profile b 96,8)]⟩,
   ⟨b.entry+128,5,[]⟩,
   ⟨b.entry+133,5,[]⟩]

theorem beforeSpaceScope (e : Loaded l a) : Scoped os.profile a.b (beforeSpaceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 123)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (.inr (.inr (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 133)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem beforeSpace (e : Loaded l a) {u0 : Cpu} {m : Bytes} {q : Input} {k : SpaceID}
    {next : Address} {ys : Slots} (act : Active a q u0 108) (id : q.space = k.value)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ((88,next)::ys)) :
    ∃ t, Path engine os.profile a.b (beforeSpaceLog os a.b) u0 t ∧
      Active a q t (callOffset k.call) ∧
      Working os.profile a.b m (bytes t.mem) (spaceSlots (os := os) (held a) k) ((88,next)::ys) ∧
      t.regs.rdi = spaceIn os.profile a.b ∧ t.regs.rsi = spaceOut os.profile a.b ∧
      t.regs.rbp = a.b.packet + next ∧ t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have pkt : wordAt (bytes u0.mem) (cell os.profile a.b 152) = a.b.packet :=
    bank.bank.value _ _ (by simp [held])
  have pos : wordAt (bytes u0.mem) (workAt a.b 88) = next := bank.work.value _ _ List.mem_cons_self
  have key := act.space.trans id
  have p0 := act.pc
  have live := act.live
  have sp := act.sp
  have f0 := act.frame
  have loc0 : u0.regs.rsp+152 = cell os.profile a.b 152 := congrArg (fun y : Address => y+152) sp
  have val0 : u0.mem.readSize .q (u0.regs.rsp+152) = a.b.packet := by
    rw [loc0,read_word _ _ (g.frameFit (d := 152) (by cases os <;> decide))]
    exact pkt
  have r0 := at_inst108 (s := u0) e f0 live p0
  let u1 := inst108 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rsp+152,8)]⟩] u0 u1 at r0
  rw [p0,loc0] at r0
  have p1 : u1.rip = a.b.entry+116 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.regs.r14+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act.work
  have val1 : u1.mem.readSize .q (u1.regs.r14+88) = next := by
    rw [loc1,read_word _ _ (g.workFit (d := 88) (by decide))]
    exact pos
  have r1 := at_inst116 (s := u1) e f0 live p1
  let u2 := inst116 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,u1.regs.r14+88,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have p2 : u2.rip = a.b.entry+120 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst120 (s := u2) e f0 live p2
  let u3 := inst120 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+123 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rsp+96 = cell os.profile a.b 96 := congrArg (fun y : Address => y+96) sp
  have r3 := at_inst123 (s := u3) e f0 live p3
  let u4 := inst123 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,u3.regs.rsp+96,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have p4 : u4.rip = a.b.entry+128 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have src : u3.regs.rsi = k.value := key
  obtain ⟨f1,mem⟩ := store_at (s := u3) e f0 (t := u4) (w := k.value)
    (x := cell os.profile a.b 96) (.inr (.inr (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) (by rw [← loc3,← src];rfl)
  have bank1 := bank.stackWrite g (i := 96) (by cases os <;> decide) (by simp [held,saved]) mem
  have r4 := at_inst128 (s := u4) e f1 live p4
  let u5 := inst128 u4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+133 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst133 (s := u5) e f1 live p5
  let u6 := inst133 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+138 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have arg : u6.regs.rdi = spaceIn os.profile a.b := by
    change u0.regs.rsp+96 = _
    rw [sp];cases os <;> rfl
  have dst : u6.regs.rsi = spaceOut os.profile a.b := by
    change u0.regs.rsp+104 = _
    rw [sp];cases os <;> rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨f1,p6,sp,act.arena,act.work,act.space,act.connection,live,act.direction,act.ambient⟩,
    (by cases os <;> exact bank1),arg,dst,((congrArg (fun z : Address => z + _) val0).trans (congrArg (fun z : Address => a.b.packet + z) val1)),rfl⟩

end Quic.FrameAck.X86_64

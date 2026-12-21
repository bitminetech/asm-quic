import Proofs.QuicFrameAckX86ThroughSent
import Proofs.QuicFrameAckX86Arithmetic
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

def readDelayLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+166,4,[(.read,workAt b 80,8)]⟩,
   ⟨b.entry+170,5,[(.write,cell os.profile b 8,8)]⟩,
   ⟨b.entry+175,4,[(.read,workAt b 72,8)]⟩,
   ⟨b.entry+179,7,[(.read,b.connection+2088,8)]⟩]

theorem readDelayScope (e : Loaded l a) : Scoped os.profile a.b (readDelayLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 166)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 80,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 80) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (.inr (.inr (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 175)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 72,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 72) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 179)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2088,8)) (.inl (g.connHit (d := 2088) (by decide) (by decide))))) ?_
  exact .empty

theorem readDelay (e : Loaded l a) {u0 : Cpu} {m : Bytes} {x : Packet}
    {next count raw cursor stop : Address} {ys : Slots} (valid : x.Valid a.b m)
    (act : Active a x.q u0 166)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ((88,next)::(80,count)::(72,raw)::ys))
    (cur : u0.regs.rbp = cursor)
    (last : u0.regs.r12 = stop) :
    ∃ t, Path engine os.profile a.b (readDelayLog os a.b) u0 t ∧
      Active a x.q t 186 ∧
      Working os.profile a.b m (bytes t.mem) ((8,count)::held a)
        ((80,count)::(72,raw)::ys) ∧
      t.regs.rbp = cursor ∧ t.regs.r12 = stop ∧
      t.regs.rax = raw ∧ t.regs.rcx = x.exponent := by
  have g := e.geometry
  have rest := bank.restrictWork (zs := (80,count)::(72,raw)::ys)
    (fun _ h => List.mem_cons_of_mem _ h)
  have p0 := act.pc
  have f0 := act.frame
  have b0 := rest
  have loc0 : u0.regs.r14+80 = workAt a.b 80 := congrArg (fun y : Address => y+80) act.work
  have value0 : u0.mem.readSize .q (u0.regs.r14+80) = count := by
    rw [loc0,read_word _ _ (g.workFit (d := 80) (by decide))]
    exact b0.work.value _ _ (by simp)
  have r0 := at_inst166 (s := u0) e f0 act.live p0
  let u1 := inst166 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.r14+80,8)]⟩] u0 u1 at r0
  rw [p0,loc0] at r0
  have p1 : u1.rip = a.b.entry+170 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.regs.rsp+8 = cell os.profile a.b 8 := congrArg (fun y : Address => y+8) act.sp
  have r1 := at_inst170 (s := u1) e f0 act.live p1
  let u2 := inst170 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have p2 : u2.rip = a.b.entry+175 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have src : u1.regs.rax = count := value0
  obtain ⟨f1,mem⟩ := store_at (s := u1) e f0 (t := u2) (w := count)
    (x := cell os.profile a.b 8) (.inr (.inr (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) (by rw [← loc1,← src];rfl)
  have b1 := b0.stackWrite g (i := 8) (by cases os <;> decide) (by simp [held,saved]) mem
  have ready : Active a x.q u2 175 :=
    ⟨f1,p2,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  have cur2 : u2.regs.rbp = cursor := cur
  have last2 : u2.regs.r12 = stop := last
  clear_value u2
  have loc2 : u2.regs.r14+72 = workAt a.b 72 := congrArg (fun y : Address => y+72) ready.work
  have value2 : u2.mem.readSize .q (u2.regs.r14+72) = raw := by
    rw [loc2,read_word _ _ (g.workFit (d := 72) (by decide))]
    exact b1.work.value _ _ (by simp)
  have r2 := at_inst175 (s := u2) e f1 ready.live p2
  let u3 := inst175 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.r14+72,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  have p3 : u3.rip = a.b.entry+179 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rbx+2088 = a.b.connection+2088 := congrArg (fun y : Address => y+2088) ready.connection
  have value3 : u3.mem.readSize .q (u3.regs.rbx+2088) = x.exponent := by
    rw [loc3,read_word _ _ (g.exponentFit)]
    exact valid.delayShift g b1
  have r3 := at_inst179 (s := u3) e f1 ready.live p3
  let u4 := inst179 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,7,[(.read,u3.regs.rbx+2088,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have p4 : u4.rip = a.b.entry+186 := by
    change u3.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨f1,p4,ready.sp,ready.arena,ready.work,ready.space,ready.connection,ready.live,ready.direction,ready.ambient⟩,
    b1,cur2,last2,value2,value3⟩

end Quic.FrameAck.X86_64

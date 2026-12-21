import Proofs.QuicFrameAckX86ThroughLimit
import Proofs.QuicFrameAckRows
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 1100000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def seedLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+359,3,[]⟩,
   ⟨b.entry+362,3,[]⟩,
   ⟨b.entry+365,5,[(.write,cell os.profile b 16,8)]⟩,
   ⟨b.entry+370,4,[(.read,cell os.profile b 0,8)]⟩,
   ⟨b.entry+374,3,[(.write,workAt b 128,8)]⟩,
   ⟨b.entry+377,4,[(.write,workAt b 136,8)]⟩,
   ⟨b.entry+381,9,[(.write,cell os.profile b 24,8)]⟩]

theorem seedScope (e : Loaded l a) : Scoped os.profile a.b (seedLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 359)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 365)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 370)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 374)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 128,8)) (.inr (.inl (g.workHit (d := 128) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 377)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 136,8)) (.inr (.inl (g.workHit (d := 136) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 381)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8)) (.inr (.inr (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))))) ?_
  exact .empty

theorem seed (e : Loaded l a) {q : Input} {u0 : Cpu} {m : Bytes} {ys : Slots}
    {cur last largest first count : Address}
    (act : Active a q u0 359)
    (bank : Working os.profile a.b m (bytes u0.mem) ((8,count)::held a) ys)
    (away : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (cursor : u0.regs.rbp = cur) (stop : u0.regs.r12 = last)
    (top : u0.regs.rcx = largest) (val : u0.regs.rdx = first) :
    ∃ t, Path engine os.profile a.b (seedLog os a.b) u0 t ∧
      Active a q t 390 ∧
      Working os.profile a.b m (bytes t.mem) ((24,1)::(16,largest-first)::(8,count)::held a)
        ((136,largest)::(128,largest-first)::ys) ∧
      t.regs.rbp = cur ∧ t.regs.r12 = last := by
  have g := e.geometry
  have p0 := act.pc
  have fresh : ∀ j ∈ ys.map Prod.fst, 128+8 ≤ j ∨ j+8 ≤ 128 := fun j hj => .inr (away j hj)
  have fresh' : ∀ j ∈ ((128,largest-first)::ys).map Prod.fst, 136+8 ≤ j ∨ j+8 ≤ 136 := by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · decide
    · have := away j hj;omega
  let u1 := inst359 u0
  have r0 := at_inst359 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+362 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst362 u1
  have r1 := at_inst362 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+365 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have sub : u2.regs.r8 = largest-first := by rw [← top,← val];rfl
  have loc2 : u2.regs.rsp+16 = cell os.profile a.b 16 := congrArg (fun x : Address => x+16) act.sp
  let u3 := inst365 u2
  have r2 := at_inst365 (s := u2) e act.frame act.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get,p2] at r2
  change Path engine os.profile a.b [⟨a.b.entry+365,5,[(.write,u2.regs.rsp+16,8)]⟩] u2 u3 at r2
  rw [loc2] at r2
  obtain ⟨f3,m3⟩ := store_at (s := u2) (t := u3) (x := cell os.profile a.b 16) (w := largest-first)
    e act.frame (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))) (by rw [← loc2,← sub];rfl)
  have b3 := bank.stackWrite g (i := 16) (by cases os <;> decide) (by simp [held,saved]) m3
  have p3 : u3.rip = a.b.entry+370 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rsp = cell os.profile a.b 0 := by simpa [cell] using act.sp
  let u4 := inst370 u3
  have r3 := at_inst370 (s := u3) e f3 act.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
  change Path engine os.profile a.b [⟨a.b.entry+370,4,[(.read,u3.regs.rsp,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  have p4 : u4.rip = a.b.entry+374 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : u4.regs.rax = workAt a.b 128 := by
    change u3.mem.readSize .q u3.regs.rsp = _
    rw [loc3,read_word _ _ (g.frameFit (d := 0) (by cases os <;> decide))]
    exact b3.bank.value 0 (a.b.work+128) (by simp [held])
  let u5 := inst374 u4
  have r4 := at_inst374 (s := u4) e f3 act.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get,p4] at r4
  change Path engine os.profile a.b [⟨a.b.entry+374,3,[(.write,u4.regs.rax,8)]⟩] u4 u5 at r4
  rw [loc4] at r4
  obtain ⟨f5,m5⟩ := store_at (s := u4) (t := u5) (x := workAt a.b 128) (w := largest-first)
    e f3 (.inr (.inl (g.workHit (d := 128) (by decide) (by decide)))) (by rw [← loc4,← sub];rfl)
  have b5 := b3.workWrite g (i := 128) (by decide) fresh m5
  have p5 : u5.rip = a.b.entry+377 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.regs.rax+8 = workAt a.b 136 := by
    change u4.regs.rax+8 = _
    rw [loc4,nextWord]
  let u6 := inst377 u5
  have r5 := at_inst377 (s := u5) e f5 act.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get,p5] at r5
  change Path engine os.profile a.b [⟨a.b.entry+377,4,[(.write,u5.regs.rax+8,8)]⟩] u5 u6 at r5
  rw [loc5] at r5
  obtain ⟨f6,m6⟩ := store_at (s := u5) (t := u6) (x := workAt a.b 136) (w := largest)
    e f5 (.inr (.inl (g.workHit (d := 136) (by decide) (by decide)))) (by rw [← loc5,← top];rfl)
  have b6 := b5.workWrite g (i := 136) (by decide) fresh' m6
  have p6 : u6.rip = a.b.entry+381 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have loc6 : u6.regs.rsp+24 = cell os.profile a.b 24 := congrArg (fun x : Address => x+24) act.sp
  let u7 := inst381 u6
  have r6 := at_inst381 (s := u6) e f6 act.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get,p6] at r6
  change Path engine os.profile a.b [⟨a.b.entry+381,9,[(.write,u6.regs.rsp+24,8)]⟩] u6 u7 at r6
  rw [loc6] at r6
  obtain ⟨f7,m7⟩ := store_at (s := u6) (t := u7) (x := cell os.profile a.b 24) (w := 1)
    e f6 (.inr (.inr (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))) (by rw [← loc6];rfl)
  have b7 := b6.stackWrite g (i := 24) (by cases os <;> decide) (by simp [held,saved]) m7
  have p7 : u7.rip = a.b.entry+390 := by
    change u6.rip+9 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨f7,p7,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,b7,cursor,stop⟩

end Quic.FrameAck.X86_64

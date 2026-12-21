import Proofs.QuicFrameAckX86FirstRead
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86FirstSites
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

def firstAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+315,5,[(.read,cell os.profile b 48,8)]⟩,
   ⟨b.entry+320,3,[]⟩,
   ⟨b.entry+323,5,[(.read,cell os.profile b 56,8)]⟩,
   ⟨b.entry+328,2,[]⟩]

theorem firstAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (firstAdvanceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 315)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 48,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 48) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 323)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 56,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 56) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstAdvance (e : Loaded l a) {q : Input} {u0 : Cpu} {cur width value : Address}
    (act : Active a q u0 315)
    (at48 : wordAt (bytes u0.mem) (cell os.profile a.b 48) = width)
    (at56 : wordAt (bytes u0.mem) (cell os.profile a.b 56) = value)
    (input : u0.regs.rdi = cur) :
    ∃ t, Path engine os.profile a.b (firstAdvanceLog os a.b) u0 t ∧
      Active a q t 334 ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rax = cur+width ∧
      t.regs.rdx = value ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have p0 := act.pc
  have loc48 : u0.regs.rsp+48 = cell os.profile a.b 48 := congrArg (fun y : Address => y+48) act.sp
  have val48 : u0.mem.readSize .q (u0.regs.rsp+48) = width := by
    rw [loc48,read_word _ _ (g.frameFit (d := 48) (by cases os <;> decide)),at48]
  have loc56 : u0.regs.rsp+56 = cell os.profile a.b 56 := congrArg (fun y : Address => y+56) act.sp
  have val56 : u0.mem.readSize .q (u0.regs.rsp+56) = value := by
    rw [loc56,read_word _ _ (g.frameFit (d := 56) (by cases os <;> decide)),at56]
  have r0 := at_inst315 (s := u0) e act.frame act.live p0
  let u1 := inst315 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+315,5,[(.read,u0.regs.rsp+48,8)]⟩] u0 u1 at r0
  rw [loc48] at r0
  have p1 : u1.rip = a.b.entry+320 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst320 (s := u1) e act.frame act.live p1
  let u2 := inst320 u1
  simp only [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+323 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst323 (s := u2) e act.frame act.live p2
  let u3 := inst323 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get,p2] at r2
  change Path engine os.profile a.b [⟨a.b.entry+323,5,[(.read,u0.regs.rsp+56,8)]⟩] u2 u3 at r2
  rw [loc56] at r2
  have p3 : u3.rip = a.b.entry+328 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst328 (s := u3) e act.frame act.live p3
  have canon : canonical (a.b.entry+334) = true :=
    (e.executable _ (g.site (d := 334) (by rw [size os];decide))).2
  have tgt : u3.rip+2+4 = a.b.entry+334 := by
    rw [p3];simp only [BitVec.add_assoc];rfl
  unfold inst328 at r3
  rw [tgt,Cpu.setRipChecked,if_pos canon] at r3
  simp only [observe,p3] at r3
  refine ⟨_,r0.append (r1.append (r2.append (r3))),
    ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,?_,
    val56,rfl,rfl⟩
  rw [BitVec.add_comm cur width,← val48,← input];rfl

def extraAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+486,5,[(.read,cell os.profile b 72,8)]⟩,
   ⟨b.entry+491,5,[(.read,cell os.profile b 80,8)]⟩,
   ⟨b.entry+496,2,[]⟩]

theorem extraAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (extraAdvanceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 486)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 72) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 491)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraAdvance (e : Loaded l a) {q : Input} {u0 : Cpu} {cur width : Address}
    (act : Active a q u0 486)
    (at72 : wordAt (bytes u0.mem) (cell os.profile a.b 72) = width)
    (at80 : wordAt (bytes u0.mem) (cell os.profile a.b 80) = cur) :
    ∃ t, Path engine os.profile a.b (extraAdvanceLog os a.b) u0 t ∧
      Active a q t 500 ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rax = cur+width ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have p0 := act.pc
  have loc72 : u0.regs.rsp+72 = cell os.profile a.b 72 := congrArg (fun y : Address => y+72) act.sp
  have val72 : u0.mem.readSize .q (u0.regs.rsp+72) = width := by
    rw [loc72,read_word _ _ (g.frameFit (d := 72) (by cases os <;> decide)),at72]
  have loc80 : u0.regs.rsp+80 = cell os.profile a.b 80 := congrArg (fun y : Address => y+80) act.sp
  have val80 : u0.mem.readSize .q (u0.regs.rsp+80) = cur := by
    rw [loc80,read_word _ _ (g.frameFit (d := 80) (by cases os <;> decide)),at80]
  have r0 := at_inst486 (s := u0) e act.frame act.live p0
  let u1 := inst486 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+486,5,[(.read,u0.regs.rsp+72,8)]⟩] u0 u1 at r0
  rw [loc72] at r0
  have p1 : u1.rip = a.b.entry+491 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst491 (s := u1) e act.frame act.live p1
  let u2 := inst491 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
  change Path engine os.profile a.b [⟨a.b.entry+491,5,[(.read,u0.regs.rsp+80,8)]⟩] u1 u2 at r1
  rw [loc80] at r1
  have p2 : u2.rip = a.b.entry+496 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst496 (s := u2) e act.frame act.live p2
  have canon : canonical (a.b.entry+500) = true :=
    (e.executable _ (g.site (d := 500) (by rw [size os];decide))).2
  have tgt : u2.rip+2+2 = a.b.entry+500 := by
    rw [p2];simp only [BitVec.add_assoc];rfl
  unfold inst496 at r2
  rw [tgt,Cpu.setRipChecked,if_pos canon] at r2
  simp only [observe,p2] at r2
  refine ⟨_,r0.append (r1.append (r2)),
    ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,?_,
    rfl,rfl⟩
  rw [BitVec.add_comm cur width,← val72,← val80];rfl

end Quic.FrameAck.X86_64

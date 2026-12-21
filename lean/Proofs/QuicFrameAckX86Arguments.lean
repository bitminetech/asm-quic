import Proofs.QuicFrameAckX86Guards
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
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+280,5,[]⟩,
   ⟨b.entry+285,5,[]⟩,
   ⟨b.entry+290,5,[]⟩]

theorem firstArgumentsScope (e : Loaded l a) : Scoped os.profile a.b (firstArgumentsLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 285)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstArguments (e : Loaded l a) {q : Input} {u0 : Cpu}
    (act : Active a q u0 280) :
    ∃ t, Path engine os.profile a.b (firstArgumentsLog os a.b) u0 t ∧
      Active a q t 295 ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rdi = a.b.slot os.profile ∧
      t.regs.rsi = arg os.profile a.b 8 ∧
      t.regs.rdx = arg os.profile a.b 16 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have p0 := act.pc
  have r0 := at_inst280 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst280 u0
  have p1 : u1.rip = a.b.entry+285 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst285 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst285 u1
  have p2 : u2.rip = a.b.entry+290 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst290 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  let u3 := inst290 u2
  have p3 : u3.rip = a.b.entry+295 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,?_,?_,?_,rfl,rfl⟩
  · change u0.regs.rsp+32 = _
    rw [act.sp];cases os <;> rfl
  · change u0.regs.rsp+40 = _
    rw [act.sp,arg_eq,scratchAt,cell];cases os <;> rfl
  · change u0.regs.rsp+48 = _
    rw [act.sp,arg_eq,scratchAt,cell];cases os <;> rfl

def extraArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+461,5,[]⟩,
   ⟨b.entry+466,5,[]⟩,
   ⟨b.entry+471,5,[]⟩]

theorem extraArgumentsScope (e : Loaded l a) : Scoped os.profile a.b (extraArgumentsLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 461)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 471)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraArguments (e : Loaded l a) {q : Input} {u0 : Cpu}
    (act : Active a q u0 461) :
    ∃ t, Path engine os.profile a.b (extraArgumentsLog os a.b) u0 t ∧
      Active a q t 476 ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rdi = a.b.slot os.profile ∧
      t.regs.rsi = arg os.profile a.b 16 ∧
      t.regs.rdx = arg os.profile a.b 24 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have p0 := act.pc
  have r0 := at_inst461 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst461 u0
  have p1 : u1.rip = a.b.entry+466 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst466 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst466 u1
  have p2 : u2.rip = a.b.entry+471 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst471 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  let u3 := inst471 u2
  have p3 : u3.rip = a.b.entry+476 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,?_,?_,?_,rfl,rfl⟩
  · change u0.regs.rsp+32 = _
    rw [act.sp];cases os <;> rfl
  · change u0.regs.rsp+48 = _
    rw [act.sp,arg_eq,scratchAt,cell];cases os <;> rfl
  · change u0.regs.rsp+56 = _
    rw [act.sp,arg_eq,scratchAt,cell];cases os <;> rfl

end Quic.FrameAck.X86_64

import Proofs.QuicFrameAckX86CopyBytes
import Proofs.QuicFrameAckX86DelaySites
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

def firstGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+216,3,[]⟩,
   ⟨b.entry+219,3,[]⟩,
   ⟨b.entry+222,3,[]⟩,
   ⟨b.entry+225,2,[]⟩]

theorem firstGuardScope (e : Loaded l a) : Scoped os.profile a.b (firstGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 219)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 225)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstGuard (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    (act : Active a q u0 216)
    (cursor : u0.regs.rbp = cur) (stop : u0.regs.r12 = last) :
    ∃ t, Path engine os.profile a.b (firstGuardLog os a.b) u0 t ∧
      Active a q t (if last.toNat ≤ cur.toNat then 330 else 227) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rdi = cur ∧ t.regs.rsi = last ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have p0 := act.pc
  have r0 := at_inst216 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst216 u0
  have p1 : u1.rip = a.b.entry+219 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst219 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst219 u1
  have p2 : u2.rip = a.b.entry+222 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst222 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  let u3 := inst222 u2
  have p3 : u3.rip = a.b.entry+225 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst225 (s := u3) e act.frame act.live p3
  simp only [observe,p3] at r3
  have cmp : Cc.ae.eval u3.flags = decide (last.toNat ≤ cur.toNat) := by
    rw [← cursor,← stop]
    exact unsignedCarry _ _ u2.flags
  simp only [inst225,cmp,decide_eq_true_eq] at r3
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+330) = true :=
      (e.executable _ (e.geometry.site (d := 330) (by rw [size os];decide))).2
    have tgt : u3.rip+2+103 = a.b.entry+330 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,cursor,stop,rfl,rfl⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+227 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,cursor,stop,rfl,rfl⟩

def extraGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+402,3,[]⟩,
   ⟨b.entry+405,3,[]⟩,
   ⟨b.entry+408,3,[]⟩,
   ⟨b.entry+411,2,[]⟩]

theorem extraGuardScope (e : Loaded l a) : Scoped os.profile a.b (extraGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 402)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 405)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 411)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraGuard (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    (act : Active a q u0 402)
    (cursor : u0.regs.rbp = cur) (stop : u0.regs.r12 = last) :
    ∃ t, Path engine os.profile a.b (extraGuardLog os a.b) u0 t ∧
      Active a q t (if last.toNat ≤ cur.toNat then 498 else 413) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rdi = cur ∧ t.regs.rsi = last ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have p0 := act.pc
  have r0 := at_inst402 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst402 u0
  have p1 : u1.rip = a.b.entry+405 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst405 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst405 u1
  have p2 : u2.rip = a.b.entry+408 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst408 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  let u3 := inst408 u2
  have p3 : u3.rip = a.b.entry+411 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst411 (s := u3) e act.frame act.live p3
  simp only [observe,p3] at r3
  have cmp : Cc.ae.eval u3.flags = decide (last.toNat ≤ cur.toNat) := by
    rw [← cursor,← stop]
    exact unsignedCarry _ _ u2.flags
  simp only [inst411,cmp,decide_eq_true_eq] at r3
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+498) = true :=
      (e.executable _ (e.geometry.site (d := 498) (by rw [size os];decide))).2
    have tgt : u3.rip+2+85 = a.b.entry+498 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,cursor,stop,rfl,rfl⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+413 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,cursor,stop,rfl,rfl⟩

end Quic.FrameAck.X86_64

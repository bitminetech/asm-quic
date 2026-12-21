import Proofs.QuicFrameAckX86GapGuard
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def widthGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+540,3,[]⟩,
   ⟨b.entry+543,3,[]⟩,
   ⟨b.entry+546,6,[]⟩]

theorem widthGuardScope (e : Loaded l a) : Scoped os.profile a.b (widthGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 540)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 543)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 546)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem widthGuard (e : Loaded l a) {q : Input} {u0 : Cpu}
    {prior need len : Address}
    (act : Active a q u0 540)
    (inr8 : u0.regs.r8 = prior)
    (inrcx : u0.regs.rcx = need)
    (inrdx : u0.regs.rdx = len) :
    ∃ t, Path engine os.profile a.b (widthGuardLog os a.b) u0 t ∧
      Active a q t (if (prior-need).toNat < len.toNat then 722 else 552) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.r8 = prior-need ∧
      t.regs.rdx = len ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have p0 := act.pc
  have r0 := at_inst540 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst540 u0
  have p1 : u1.rip = a.b.entry+543 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst543 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst543 u1
  have p2 : u2.rip = a.b.entry+546 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst546 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  have sub : u2.regs.r8 = prior-need := by
    rw [← inr8,← inrcx];rfl
  have test : Cc.b.eval u2.flags = decide ((prior-need).toNat < len.toNat) := by
    rw [← sub,← inrdx]
    change (Flags.sub .q _ _ u1.flags).cf = _
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q]
    rfl
  simp only [inst546,test,decide_eq_true_eq] at r2
  by_cases take : (prior-need).toNat < len.toNat
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+722) = true :=
      (e.executable _ (e.geometry.site (d := 722) (by rw [size os];decide))).2
    have tgt : u2.rip+6+170 = a.b.entry+722 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      sub,inrdx,rfl,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+6 = a.b.entry+552 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      sub,inrdx,rfl,rfl⟩

end Quic.FrameAck.X86_64

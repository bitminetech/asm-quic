import Proofs.QuicFrameAckARM64GapGuard
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def widthGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+452,4,[]⟩,
   ⟨b.entry+456,4,[]⟩,
   ⟨b.entry+460,4,[]⟩]

theorem widthGuardScope (e : Loaded l a) : Scoped os.profile a.b (widthGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem widthGuard (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    {prior need len : Address}
    (act : Active a q u0 452)
    (in25 : reg u0 25 = prior)
    (in11 : reg u0 11 = need)
    (in10 : reg u0 10 = len) :
    ∃ t, Path engine os.profile a.b (widthGuardLog os a.b) u0 t ∧
      Active a q t (if (prior-need).toNat < len.toNat then 592 else 464) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 12 = prior-need ∧
      reg t 10 = len ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 26 = reg u0 26 := by
  have p0 := act.pc
  have r0 := at_inst452 (s := u0) e act.frame act.live p0
  let u1 := inst452 u0
  have p1 : u1.pc = a.b.entry+456 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst456 (s := u1) e act.frame act.live p1
  let u2 := inst456 u1
  have p2 : u2.pc = a.b.entry+460 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst460 (s := u2) e act.frame act.live p2
  have sub : reg u2 12 = prior-need := by
    rw [← in25,← in11];rfl
  have test : ConditionHolds .HI u2.pstate = decide ((prior-need).toNat < len.toNat) := by
    rw [← sub,← in10]
    exact above _ _
  simp only [inst460,test,decide_eq_true_eq] at r2
  by_cases take : (prior-need).toNat < len.toNat
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+132 = a.b.entry+592 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      sub,in10,rfl,rfl,rfl,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      sub,in10,rfl,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64

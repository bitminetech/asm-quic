import Proofs.QuicFrameAckARM64LoopGate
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

def gapGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[(.read,cell os.profile b 120,16)]⟩,
   ⟨b.entry+440,4,[]⟩,
   ⟨b.entry+444,4,[]⟩,
   ⟨b.entry+448,4,[]⟩]

theorem gapGuardScope (e : Loaded l a) : Scoped os.profile a.b (gapGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,16)) (.inr (.inr (.inr (.inr (g.frameRead (d := 120) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gapGuard (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    {prior cur gap len : Address}
    (act : Active a q u0 432)
    (at120 : wordAt (bytes u0.mem) (cell os.profile a.b 120) = gap)
    (at128 : wordAt (bytes u0.mem) (cell os.profile a.b 128) = len)
    (in0 : reg u0 0 = cur)
    (in25 : reg u0 25 = prior) :
    ∃ t, Path engine os.profile a.b (gapGuardLog os a.b) u0 t ∧
      Active a q t (if prior.toNat < (gap+2).toNat then 592 else 452) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 20 = cur ∧
      reg t 25 = prior ∧
      reg t 11 = gap+2 ∧
      reg t 10 = len ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 26 = reg u0 26 := by
  have g := e.geometry
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc120 : u0.sp+120 = cell os.profile a.b 120 := by
    rw [act.sp];rfl
  have val120 : u0.mem.read64 (u0.sp+120) = gap := by
    rw [loc120,read_word _ _ (g.frameFit (d := 120) (by cases os <;> decide)),at120]
  have loc128 : u0.sp+120+8 = cell os.profile a.b 128 := by
    rw [act.sp];rw [BitVec.add_assoc];rfl
  have val128 : u0.mem.read64 (u0.sp+120+8) = len := by
    rw [loc128,read_word _ _ (g.frameFit (d := 128) (by cases os <;> decide)),at128]
  have p0 := act.pc
  have r0 := at_inst432 (s := u0) e act.frame act.live p0
  let u1 := inst432 u0
  have p1 : u1.pc = a.b.entry+436 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst436 (s := u1) e act.frame act.live p1 al
    (Framed.read (s := u1) e act.frame _ _ (by change reads os.profile a.b (u0.sp+120) 8;rw [loc120];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 120) (by cases os <;> decide) (by decide))))))))
    (Framed.read (s := u1) e act.frame _ _ (by change reads os.profile a.b (u0.sp+120+8) 8;rw [loc128];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 128) (by cases os <;> decide) (by decide))))))))
  let u2 := inst436 u1
  change Path engine os.profile a.b [⟨a.b.entry+436,4,[(.read,u0.sp+120,16)]⟩] u1 u2 at r1
  rw [loc120] at r1
  have p2 : u2.pc = a.b.entry+440 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst440 (s := u2) e act.frame act.live p2
  let u3 := inst440 u2
  have p3 : u3.pc = a.b.entry+444 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst444 (s := u3) e act.frame act.live p3
  let u4 := inst444 u3
  have p4 : u4.pc = a.b.entry+448 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst448 (s := u4) e act.frame act.live p4
  have plus : reg u4 11 = gap+2 := by rw [← val120];rfl
  have test : ConditionHolds .HI u4.pstate = decide (prior.toNat < (gap+2).toNat) := by
    rw [← in25,← plus]
    exact above _ _
  simp only [inst448,test,decide_eq_true_eq] at r4
  by_cases take : prior.toNat < (gap+2).toNat
  · rw [if_pos take] at r4 ⊢
    have tgt : u4.pc+144 = a.b.entry+592 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r4
    exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4)))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      in0,in25,plus,val128,rfl,rfl,rfl⟩
  · rw [if_neg take] at r4 ⊢
    have tgt : u4.pc+4 = a.b.entry+452 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r4
    exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4)))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      in0,in25,plus,val128,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64

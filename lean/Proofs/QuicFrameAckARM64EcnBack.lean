import Proofs.QuicFrameAckARM64EcnCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64EcnSites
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

def ecnBackLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+540,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+544,4,[(.read,cell os.profile b 136,8)]⟩,
   ⟨b.entry+548,4,[]⟩]

theorem ecnBackScope (e : Loaded l a) : Scoped os.profile a.b (ecnBackLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 540)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 216,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 544)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 136,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ecnBack (e : Loaded l a) {q : Input} {u0 : Arm64.State} {next : Address}
    (act : Active a q u0 540)
    (pkt : wordAt (bytes u0.mem) (cell os.profile a.b 216) = a.b.packet)
    (pos : wordAt (bytes u0.mem) (cell os.profile a.b 136) = next)
    {index : Address} (count : reg u0 26 = index) :
    ∃ t, Path engine os.profile a.b (ecnBackLog os a.b) u0 t ∧
      Active a q t 552 ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 20 = a.b.packet + next ∧ reg t 26 = index := by
  have g := e.geometry
  have p0 := act.pc
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc0 : u0.sp+216 = cell os.profile a.b 216 := congrArg (fun y : Address => y+216) act.sp
  have val0 : u0.mem.read64 (u0.sp+216) = a.b.packet := by
    rw [loc0,read_word _ _ (g.frameFit (d := 216) (by cases os <;> decide))]
    exact pkt
  let u1 := inst540 u0
  have r0 := at_inst540 (s := u0) e act.frame act.live p0 al
    (Framed.read (s := u0) e act.frame _ _ (by rw [loc0];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 216) (by cases os <;> decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+540,4,[(.read,u0.sp+216,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have p1 : u1.pc = a.b.entry+544 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.sp+136 = cell os.profile a.b 136 := congrArg (fun y : Address => y+136) act.sp
  have val1 : u1.mem.read64 (u1.sp+136) = next := by
    rw [loc1,read_word _ _ (g.frameFit (d := 136) (by cases os <;> decide))]
    exact pos
  let u2 := inst544 u1
  have r1 := at_inst544 (s := u1) e act.frame act.live p1 al
    (Framed.read (s := u1) e act.frame _ _ (by rw [loc1];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by cases os <;> decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+544,4,[(.read,u1.sp+136,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  have p2 : u2.pc = a.b.entry+548 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst548 u2
  have r2 := at_inst548 (s := u2) e act.frame act.live p2
  have p3 : u3.pc = a.b.entry+552 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
    (by rw [← val0,← val1];rfl),count⟩

end Quic.FrameAck.ARM64

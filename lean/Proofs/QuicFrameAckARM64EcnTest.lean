import Proofs.QuicFrameAckARM64Reject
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

def ecnTestLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+496,4,[(.read,workAt b 96,8)]⟩,
   ⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[]⟩]

theorem ecnTestScope (e : Loaded l a) : Scoped os.profile a.b (ecnTestLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 96,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Arm64

theorem ecnTest (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : Arm64.State}
    (kind : x.q.kind = 2 ∨ x.q.kind = 3) (h : Gate a x delay 0 prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (ecnTestLog os a.b) u0 t ∧
      Active a x.q t (if x.ecn then 508 else 552) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 20 = pointer a.b x wire ∧
      reg t 21 = packetEnd a.b ∧
      reg t 26 = BitVec.ofNat 64 rs.length := by
  have g := e.geometry
  have act : Active a x.q u0 496 := h.live
  have top : wordAt (bytes u0.mem) (workAt a.b 96) = x.q.kind := h.bank.work.value 96 x.q.kind (by simp [retained])
  have loc : reg u0 28+96 = workAt a.b 96 := congrArg (fun x : Address => x+96) act.work
  have load : u0.mem.read64 (reg u0 28+96) = x.q.kind := by
    rw [loc,read_word _ _ (g.workFit (d := 96) (by decide)),top]
  have p0 := act.pc
  have r0 := at_inst496 (s := u0) e act.frame act.live p0
    (Framed.read (s := u0) e act.frame _ _ (by change reads os.profile a.b (reg u0 28+96) 8;rw [loc];exact (.inr (.inr (.inr (.inl (g.workHit (d := 96) (by decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[(.read,reg u0 28+96,8)]⟩] u0 (inst496 u0) at r0
  rw [loc] at r0
  let u1 := inst496 u0
  have p1 : u1.pc = a.b.entry+500 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst500 (s := u1) e act.frame act.live p1
  let u2 := inst500 u1
  have p2 : u2.pc = a.b.entry+504 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst504 (s := u2) e act.frame act.live p2
  have test : ConditionHolds .NE u2.pstate = decide (x.q.kind ≠ 3) := by
    change ConditionHolds .NE (AddWithCarry64 (u0.mem.read64 (reg u0 28+96)) (~~~3#64) true).2 = _
    rw [load]
    rcases kind with k|k <;> rw [k] <;> decide +kernel
  simp only [inst504,test,decide_eq_true_eq] at r2
  simp only [Packet.ecn,beq_iff_eq]
  by_cases take : x.q.kind ≠ 3
  · rw [if_pos take] at r2
    rw [if_neg take]
    have tgt : u2.pc+48 = a.b.entry+552 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      h.cursor,h.stop,h.index⟩
  · rw [if_neg take] at r2
    rw [if_pos (Decidable.byContradiction take)]
    have tgt : u2.pc+4 = a.b.entry+508 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r2
    exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      h.cursor,h.stop,h.index⟩

end Quic.FrameAck.ARM64

import Proofs.QuicFrameAckARM64WidthGuard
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

def rowCheckLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+464,4,[]⟩,
   ⟨b.entry+468,4,[]⟩,
   ⟨b.entry+472,4,[]⟩]

theorem rowCheckScope (e : Loaded l a) : Scoped os.profile a.b (rowCheckLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowCheck (e : Loaded l a) {q : Input} {u0 : Arm64.State} {m : Bytes} {ys : Slots}
    {prior count index : Nat} {hi len : Address}
    (act : Active a q u0 464)
    (bank : Working os.profile a.b m (bytes u0.mem) (loopSlots a count prior index) ys)
    (room : index < Expected.capacity)
    (top : reg u0 12 = hi) (width : reg u0 10 = len)
    (pos : reg u0 26 = BitVec.ofNat 64 index) :
    ∃ t, Path engine os.profile a.b (rowCheckLog os a.b) u0 t ∧
      Active a q t 476 ∧
      Working os.profile a.b m (bytes t.mem) (loopSlots a count prior index) ys ∧
      reg t 25 = hi-len ∧ reg t 12 = hi ∧
      reg t 26 = BitVec.ofNat 64 index ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 := by
  have g := e.geometry
  change index < 763 at room
  have small : (BitVec.ofNat 64 index).toNat < (763 : Address).toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact room
  have p0 := act.pc
  have r0 := at_inst464 (s := u0) e act.frame act.live p0
  let u1 := inst464 u0
  have p1 : u1.pc = a.b.entry+468 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst468 (s := u1) e act.frame act.live p1
  let u2 := inst468 u1
  have p2 : u2.pc = a.b.entry+472 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst472 (s := u2) e act.frame act.live p2
  have test : ConditionHolds .CS u2.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u0 26) (~~~763#64) true).2 = false
    rw [unsignedCarry,pos]
    exact decide_eq_false (Nat.not_le.mpr small)
  simp only [inst472,test,Bool.false_eq_true,if_false] at r2
  have tgt : u2.pc+4 = a.b.entry+476 := by rw [p2,BitVec.add_assoc];rfl
  rw [tgt] at r2
  exact ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,bank,by rw [← top,← width];rfl,top,pos,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64

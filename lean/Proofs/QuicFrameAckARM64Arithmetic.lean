import Proofs.QuicFrameAckScaleValue
import Proofs.QuicFrameAckARM64Setup
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64DelaySites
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

def arithmeticLog (b : Buffers) : List Event :=
  [⟨b.entry+156,4,[]⟩,
   ⟨b.entry+160,4,[]⟩,
   ⟨b.entry+164,4,[]⟩,
   ⟨b.entry+168,4,[]⟩]

theorem arithmeticScope (e : Loaded l a) : Scoped os.profile a.b (arithmeticLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem zeroFlag (a b : Address) : ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem arithmetic (e : Loaded l a) {u0 : Arm64.State} {q : Input} {raw ex : Address}
    (act : Active a q u0 156) (cap : ex.toNat ≤ 20)
    (value : reg u0 9 = raw) (shift : reg u0 10 = ex) :
    ∃ t, Path engine os.profile a.b (arithmeticLog a.b) u0 t ∧ Active a q t 172 ∧
      t.mem = u0.mem ∧ reg t 20 = reg u0 20 ∧ reg t 21 = reg u0 21 ∧ reg t 24 = reg u0 24 ∧
      reg t 9 = scaled raw ex := by
  have p0 := act.pc
  have r0 := at_inst156 (s := u0) e act.frame act.live p0
  let u1 := inst156 u0
  change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+160 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst160 (s := u1) e act.frame act.live p1
  let u2 := inst160 u1
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+164 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst164 (s := u2) e act.frame act.live p2
  let u3 := inst164 u2
  change Path engine os.profile a.b [⟨a.b.entry+164,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+168 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst168 (s := u3) e act.frame act.live p3
  let u4 := inst168 u3
  change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+172 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨act.frame,p4,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,
      act.live,act.vectors,act.platform⟩,rfl,rfl,rfl,rfl,?_⟩
  let v := reg u0 9 <<< ((reg u0 10).toNat % 64)
  change (if ConditionHolds .EQ (AddWithCarry64 (v >>> ((reg u0 10).toNat % 64))
    (~~~reg u0 9) true).2 then v else ~~~0#64) = _
  unfold v
  rw [zeroFlag,value,shift,Nat.mod_eq_of_lt (show ex.toNat < 64 by omega)]
  simp only [decide_eq_true_eq]
  exact scaleValue raw ex cap

end Quic.FrameAck.ARM64

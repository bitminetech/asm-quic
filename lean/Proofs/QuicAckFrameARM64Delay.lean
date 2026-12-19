import Proofs.QuicAckFrameDelay
import Proofs.QuicAckFrameARM64Accum

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

variable {bs : List UInt8}

theorem subCarry (x y : Address) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)


theorem elapsedResult (h : Valid x) :
    (if ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 x.now) (~~~(BitVec.ofNat 64 x.received)) true).2
    then (0 : Address) else (AddWithCarry64 (BitVec.ofNat 64 x.now) (~~~(BitVec.ofNat 64 x.received)) true).1) =
      BitVec.ofNat 64 (elapsed x) := by
  rw [compareCC,clockNat h,arrivalNat h,subCarry]
  by_cases le : x.received ≤ x.now
  · rw [if_neg (by simp [Nat.not_lt.mpr le]),elapsedWord le]
  · rw [if_pos (by simp [Nat.lt_of_not_ge le]),elapsedZero le]

theorem Accum.same (q : Accum a x i n bs s) (mem : t.mem = s.mem)

    (sp : t.sp = s.sp) (vec : t.vregs = s.vregs) (next : reg t 0 = reg s 0)
    (keep : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j) :
    Accum a x i n bs t := by
  refine ⟨⟨⟨?_,sp.trans q.cursor.sp,(keep 19 (by decide)).trans q.cursor.state,
    (keep 20 (by decide)).trans q.cursor.request,(keep 22 (by decide)).trans q.cursor.answer,
    vec.trans q.cursor.vector,?_⟩,(keep 21 (by decide)).trans q.cursor.slot,
    (keep 23 (by decide)).trans q.cursor.left⟩,?_,next.trans q.next⟩
  · rw [mem];exact q.cursor.saved
  · intro j hj
    refine (keep j ?_).trans (q.cursor.fixed j hj)
    rcases hj with rfl|h <;> first | decide | omega
  · rw [mem];exact q.pkt

end Quic.AckFrame.ARM64

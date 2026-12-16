import Proofs.QuicRecordGoneAccounting
import Proofs.QuicRingTidyByteBridge

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address)

theorem inFlight_test (m : Bytes) (r : Request) :
    (metadata m r &&& 67108864 != 0) = inFlight m r := by
  refine (RingTidy.mask_bit (metadata m r) 26 (by decide)).trans ?_
  rw [BitVec.getLsbD]
  simp [inFlight,metadata_nat,flag,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem inFlight_shift (m : Bytes) (r : Request) :
    ((metadata m r >>> (24 : Nat)) &&& 4 != 0) = inFlight m r := by
  refine (RingTidy.mask_bit (metadata m r >>> (24 : Nat)) 2 (by decide)).trans ?_
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD]
  simp [inFlight,metadata_nat,flag,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem eliciting_test (m : Bytes) (r : Request) :
    (metadata m r &&& 33554432 != 0) = eliciting m r := by
  refine (RingTidy.mask_bit (metadata m r) 25 (by decide)).trans ?_
  rw [BitVec.getLsbD]
  simp [eliciting,metadata_nat,flag,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem eliciting_shift (m : Bytes) (r : Request) :
    ((metadata m r >>> (24 : Nat)) &&& 2 != 0) = eliciting m r := by
  refine (RingTidy.mask_bit (metadata m r >>> (24 : Nat)) 1 (by decide)).trans ?_
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD]
  simp [eliciting,metadata_nat,flag,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

end Quic.RecordGone.Registered
import Proofs.QuicDropSpaceRecordsMemory
import Proofs.QuicRecordGoneReference

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
variable {n : Nat}

theorem sizeBound (n : Nat) : packetSize n < 2^64 := by unfold packetSize;omega
theorem spaceBound (n : Nat) : packetSpace n < 2^64 := by unfold packetSpace;omega

theorem sizeMask (h : n < 2^64) : w n &&& 65535#64 = w (packetSize n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,wn h,wn (sizeBound _)]
  change n &&& (2^16 - 1) = n%65536
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem spaceMask (h : n < 2^64) : (w n >>> (16 : Nat)) &&& 255#64 = w (packetSpace n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,wn h,wn (spaceBound _),Nat.shiftRight_eq_div_pow]
  change (n/65536) &&& (2^8 - 1) = (n/65536)%256
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem liveMask (n : Nat) : (w n &&& 0x1000000#64 != 0) = live n := by
  have mask := RingTidy.mask_bit (w n) 24 (by decide)
  refine mask.trans ?_
  rw [w,BitVec.getLsbD_ofNat];simp [live]

theorem flightMask (n : Nat) : ((w n >>> (24 : Nat)) &&& 4#64 != 0) = inFlight n := by
  have mask := RingTidy.mask_bit (w n >>> (24 : Nat)) 2 (by decide)
  refine mask.trans ?_
  rw [BitVec.getLsbD_ushiftRight,w,BitVec.getLsbD_ofNat];simp [inFlight]

theorem retireMask (h : n < 2^64) (l : live n = true) :
    w n &&& 0xfffffffffeffffff#64 = w (retire n) := by
  have flag : Quic.RecordGone.flag (w n).toNat 0 = true := by
    rw [wn h]
    simpa [live,Quic.RecordGone.flag,Nat.testBit_eq_decide_div_mod_eq] using l
  rw [Quic.RecordGone.clear_word _ flag,wn h]
  rfl

theorem subMask {m : Nat} (a : n < 2^64) (b : m < 2^64) :
    (if w m ≤ w n then w n - w m else 0) = w (n-m) := by
  apply BitVec.eq_of_toNat_eq
  rw [Quic.RecordGone.saturating_sub,wn a,wn b,wn (by omega)]

theorem endpoint {r : Ring} (i : Nat) (state : Quic.Baseline.Address) :
    offset state (position r i) + 16 = offset state (r.infoOffset i) :=
  Registered.add state (position r i) 16

end Registered

end Quic.DropSpaceRecords

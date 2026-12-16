import Proofs.QuicRecordGoneDebit
import Proofs.QuicRecordGoneSpaceValue

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address)
open Quic.StreamLost (writeWord)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {m b : Bytes} {n : Nat}

theorem byte_account (valid : Entry m b n) (k : Nat) (hk : k < 8) :
    let r := request b
    (account m r (r.record + 16 + k)).toNat = (info m r - 2^24) / 2^(8*k) % 256 := by
  let r := request b
  let i := r.record + 16 + k
  have apart : r.connection+2520 ≤ r.record ∨ r.record+128 ≤ r.connection :=
    disjoint_record valid
  have neq (j : Nat) (lo : r.connection ≤ j) (hi : j+8 ≤ r.connection+2520)
      (u : Bytes) (v : Address) : writeWord u j v i = u i := by
    unfold writeWord
    rw [if_neg (by unfold i;omega)]
  have flight := neq (flightOffset r) (by unfold flightOffset;omega)
    (by unfold flightOffset;omega)
  have off := space_offset m r
  have count := neq (r.connection + numberSpace m r + 488) (by omega) (by omega)
  have clear : account m r i = cleared m r i := by
    have step : afterFlight m r i = cleared m r i := by
      unfold afterFlight;split
      · exact flight _ _
      rfl
    have eq := account_eq valid
    change account m r = _ at eq
    rw [eq]
    split
    · exact (count _ _).trans step
    exact step
  have eq : cleared m r = putWord m (r.record + 16) (info m r - 2^24) := cleared_eq valid
  change (account m r i).toNat = _
  rw [clear,eq]
  have inWord : r.record + 16 ≤ i ∧ i < r.record + 16 + 8 := by unfold i;omega
  have atK : i - (r.record+16) = k := by unfold i;omega
  simp [putWord,inWord,EthLib.Base.ByteOrder.toLE,atK,Nat.shiftRight_eq_div_pow]
  rfl

theorem byte_space (valid : Entry m b n) :
    let r := request b
    (account m r (r.record+18)).toNat = packetSpace (info m r) := by
  let r := request b
  have live : flag (info m r) 0 = true := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bit : info m r / 2^24 % 2 = 1 := by simpa [flag] using live
  have h : (account m r (r.record+18)).toNat = (info m r - 2^24) / 2^16 % 256 :=
    byte_account valid 2 (by decide)
  change (account m r (r.record+18)).toNat = packetSpace (info m r)
  rw [h,packetSpace];omega

theorem byte_frames (valid : Entry m b n) :
    let r := request b
    (account m r (r.record+20)).toNat = (frameCalls m r).length := by
  let r := request b
  have live : flag (info m r) 0 = true := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bit : info m r / 2^24 % 2 = 1 := by simpa [flag] using live
  have h : (account m r (r.record+20)).toNat = (info m r - 2^24) / 2^32 % 256 :=
    byte_account valid 4 (by decide)
  change (account m r (r.record+20)).toNat = (frameCalls m r).length
  rw [h,call_count,frameCount];omega

theorem frame_bits (m : Bytes) (r : Request) :
    ((metadata m r >>> (32 : Nat)) &&& 255) = BitVec.ofNat 64 (frameCalls m r).length := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,metadata_nat,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,call_count,Nat.mod_eq_of_lt (by unfold frameCount;omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem frames_le (valid : Entry m b n) :
    (frameCalls m (request b)).length ≤ 6 := by
  rw [call_count]
  exact valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def frameOffset (r : Request) (i : Nat) := BitVec.ofNat 64 (r.record + 24 + 16*i)

theorem next_frame (r : Request) (i : Nat) :
    frameOffset r i + 16 = frameOffset r (i+1) := by
  unfold frameOffset
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add _ 16];rfl

theorem left_nonzero {i : Nat} (valid : Entry m b n) (h : i ≤ (frameCalls m (request b)).length) :
    BitVec.ofNat 64 ((frameCalls m (request b)).length - i) = 0 ↔
      i = (frameCalls m (request b)).length := by
  have bound := frames_le valid
  constructor
  · intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    change _ = 0 at this
    omega
  intro eq;rw [eq,Nat.sub_self];rfl

theorem progress_transport {i : Nat} {old : List Nat} {x y : Bytes}
    (prev : Progress n m b i old x) (same : Same n y x) :
    Progress n m b i old y := by
  cases prev with
  | start ok => exact .start (fun j hj => (same j hj).trans (ok j hj))
  | advance prev idx effect =>
    refine .advance prev idx ?_
    cases effect with
    | loss kind result => exact .loss kind (fun j hj => (same j hj).trans (result j hj))
    | ack kind heap queue pre distinct result final =>
      exact .ack kind heap queue pre distinct result (fun j hj => (same j hj).trans (final j hj))

theorem more_frame (r : Request) (i : Nat) :
    frameOffset r i = BitVec.ofNat 64 r.record + 24 + BitVec.ofNat 64 (16*i) := by
  simp only [frameOffset,BitVec.ofNat_add];rfl

theorem left_dec {i len : Nat} (lt : i < len) :
    BitVec.ofNat 64 (len - i) - 1 = BitVec.ofNat 64 (len - (i+1)) := by
  rw [show len-i = len-(i+1)+1 by omega,BitVec.ofNat_add];simp;bv_omega

theorem ack_zero {mem : Bytes} {p : Buffers} (a : Input mem p) :
    ackWord mem p = 0 ↔ (request (requestBytes mem p)).acknowledged = false := by
  have bound : RecordGone.readLE (requestBytes mem p) 16 8 ≤ 1 :=
    a.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have num : (ackWord mem p).toNat = RecordGone.readLE (requestBytes mem p) 16 8 :=
    input_nat mem p 16
  change _ ↔ (_ == 1) = false
  rw [beq_eq_false_iff_ne]
  constructor
  · intro h
    rw [h] at num
    change 0 = _ at num
    omega
  intro h
  apply BitVec.eq_of_toNat_eq
  change _ = 0
  omega

end Quic.RecordGone.Registered
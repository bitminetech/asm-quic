import Proofs.QuicStreamTellFrontKeep

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 1500000

theorem lowMask (v : Address) :
    v &&& 7 = BitVec.ofNat 64 (v.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat]
  change v.toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change v.toNat % 8 = _
  omega

theorem splitMask (v : Address) : (v &&& (-8)) + (v &&& 7) = v := by
  rw [BitVec.add_eq_or_of_and_eq_zero,← BitVec.and_or_distrib_left]
  · exact BitVec.and_allOnes
  · rw [BitVec.and_assoc,BitVec.and_comm _ (v &&& 7),BitVec.and_assoc]
    simp

theorem roundMask (n : Nat) :
    BitVec.ofNat 64 n &&& (-8) = BitVec.ofNat 64 (n/8*8) := by
  have eq := splitMask (BitVec.ofNat 64 n)
  have small : (BitVec.ofNat 64 n).toNat % 8 = n % 8 := by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [lowMask,small] at eq
  have full : BitVec.ofNat 64 (n/8*8) + BitVec.ofNat 64 (n%8) = BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add,show n/8*8+n%8 = n by omega]
  have cancel := congrArg (fun x : Address => x - BitVec.ofNat 64 (n%8)) (eq.trans full.symm)
  simpa only [BitVec.add_sub_cancel] using cancel

def budget (r : Nat) := r/8*8-32
def portion (r len : Nat) := min len (budget r)
def dataBytes (n : Nat) := 32+(n+7)/8*8

theorem budgetWord {r : Nat} (fits : 40 ≤ r) :
    (BitVec.ofNat 64 r &&& (-8)) - 32 = BitVec.ofNat 64 (budget r) := by
  rw [roundMask]
  have sum : BitVec.ofNat 64 (budget r) + 32 = BitVec.ofNat 64 (r/8*8) := by
    change _ + BitVec.ofNat 64 32 = _
    rw [← BitVec.ofNat_add,show budget r + 32 = r/8*8 by unfold budget;omega]
  rw [← sum,BitVec.add_sub_cancel]

theorem dataWord (n : Nat) :
    (BitVec.ofNat 64 n + 39) &&& (-8) = BitVec.ofNat 64 (dataBytes n) := by
  change (BitVec.ofNat 64 n + BitVec.ofNat 64 39) &&& (-8) = _
  rw [← BitVec.ofNat_add,roundMask,show (n+39)/8*8 = dataBytes n by unfold dataBytes;omega]

theorem dataSize (x : Segment) (r : Nat) :
    (Notice.data (x.data.take (portion r x.data.length))).size = dataBytes (portion r x.data.length) := by
  rw [Notice.size,List.length_take,Nat.min_eq_left (by exact Nat.min_le_left _ _)]
  rfl

variable {b : Buffers} {m : Bytes} {p : Profile} {q : Request} {s : State} {r len : Nat}

theorem RoomSource.small (src : RoomSource b m q s) (g : Geometry p b) : room q s < 2^64 := by
  unfold room Room.available
  rw [src.extent]
  have := g.size
  omega

theorem RoomSource.dataReady (src : RoomSource b m q s) (aligned : s.count % 8 = 0)
    (fits : 40 ≤ room q s) (len : Nat) :
    ListReady b m s.count (dataBytes (portion (room q s) len)) := by
  exact src.ready aligned (largest len (room q s) fits).1
    (by unfold dataBytes;omega) (by unfold dataBytes;omega)

theorem choosePortion (small : r < 2^64) (bound : len < 2^64) :
    (BitVec.ofNat 64 len ≤ BitVec.ofNat 64 (budget r)) ↔ len ≤ budget r := by
  rw [BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (by unfold budget;omega)]

end Quic.StreamTell.Registered

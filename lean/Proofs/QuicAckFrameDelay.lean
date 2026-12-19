import Proofs.QuicAckFrameTag

namespace Quic.AckFrame.Registered
open Quic.Baseline EthLib.Networking.Quic

variable {x : Input}

def elapsed (x : Input) := x.now - x.received
def scaled (x : Input) := elapsed x / 8
def limited (x : Input) := min (scaled x) 1073741823

theorem delayApp (eq : x.space = 2) : number (delay x) = BitVec.ofNat 64 (limited x) := by
  simp only [number,delay,if_pos eq];rfl

theorem delayEarly (ne : x.space ≠ 2) : number (delay x) = 0 := by
  simp only [number,delay,if_neg ne];rfl

theorem elapsed_bound (h : Valid x) : elapsed x < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.clock

theorem scaledNat (h : Valid x) : (BitVec.ofNat 64 (scaled x)).toNat = scaled x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (elapsed_bound h))

theorem spaceNat (h : Valid x) : (BitVec.ofNat 64 x.space).toNat = x.space :=
  Nat.mod_eq_of_lt (by have := h.id;omega)

theorem arrivalNat (h : Valid x) : (BitVec.ofNat 64 x.received).toNat = x.received :=
  Nat.mod_eq_of_lt h.arrival

theorem clockNat (h : Valid x) : (BitVec.ofNat 64 x.now).toNat = x.now :=
  Nat.mod_eq_of_lt h.clock

theorem elapsedWord (le : x.received ≤ x.now) :
    BitVec.ofNat 64 x.now - BitVec.ofNat 64 x.received = BitVec.ofNat 64 (elapsed x) :=
  subNat le

theorem elapsedZero (lt : ¬ x.received ≤ x.now) : BitVec.ofNat 64 (elapsed x) = 0 := by
  rw [elapsed,Nat.sub_eq_zero_of_le (by omega)];rfl

theorem scaledWord (h : Valid x) :
    BitVec.ofNat 64 (elapsed x) >>> 3 = BitVec.ofNat 64 (scaled x) := shrNat (elapsed_bound h) 3

theorem receivedAddress (b : Buffers) : rangeAt b 0 - 48 = b.space + 32 := by
  change b.space + 80 - 48 = _
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

end Quic.AckFrame.Registered

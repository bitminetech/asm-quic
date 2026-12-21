import Proofs.QuicFrameAckRows
import Proofs.QuicFrameAckFirstResult

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

def packetIndex (x : Packet) (wire : Wire) := x.first + (x.wire.length-wire.length)

def pointer (b : Buffers) (x : Packet) (wire : Wire) :=
  b.packet + BitVec.ofNat 64 (packetIndex x wire)

def packetEnd (b : Buffers) := b.packet + BitVec.ofNat 64 b.stop

def retained (x : Packet) (delay : Nat) : Slots :=
  [(88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)),(104,0),(96,x.q.kind)]

def baseRequest (x : Packet) (delay : Nat) : Request :=
  ⟨x.q.space.toNat, delayMicros delay x.exponent.toNat, []⟩

def remaining (x : Packet) (delay count prior : Nat) (rs : List Range) (wire : Wire) :=
  additional x.wire.length (baseRequest x delay) x.ecn count prior rs wire

theorem retainedBound (x : Packet) (delay : Nat) :
    ∀ j ∈ (retained x delay).map Prod.fst, j+8 ≤ 128 := by
  intro j hj
  simp [retained] at hj
  omega

theorem subNat {n k : Nat} (ok : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel ok)
  rw [BitVec.ofNat_add] at eq
  exact (congrArg (· - BitVec.ofNat 64 k) eq).symm.trans (BitVec.add_sub_cancel _ _)

theorem firstBank {p : Profile} {b : Buffers} {m t : Bytes} {xs : Slots}
    {x : Packet} {delay largest first : Nat}
    (h : Working p b m t xs
      ((136,BitVec.ofNat 64 largest)::(128,BitVec.ofNat 64 (largest-first))::
       (88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat))::
       (64,BitVec.ofNat 64 largest)::(104,0)::(96,x.q.kind)::[])) :
    Working p b m t xs (rows [⟨largest-first,largest⟩] ++ retained x delay) := by
  apply h.restrictWork
  intro w hw
  simp [rows,rowOffset,retained] at hw ⊢
  rcases hw with h|h|h|h|h <;> simp [h]

theorem pointerNext {x : Packet} {wire tail : Wire} (b : Buffers)
    (upper : wire.length ≤ x.wire.length) (le : tail.length ≤ wire.length) :
    pointer b x wire + BitVec.ofNat 64 (wire.length-tail.length) = pointer b x tail := by
  unfold pointer packetIndex
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

end Quic.FrameAck.Registered

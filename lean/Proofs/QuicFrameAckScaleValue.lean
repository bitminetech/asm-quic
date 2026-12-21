import Proofs.QuicFrameAck
import Proofs.QuicFrameAckSpaceChoice

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

def scaled (raw ex : Address) := BitVec.ofNat 64 (delayMicros raw.toNat ex.toNat)

theorem scaleValue (raw ex : Address) (cap : ex.toNat ≤ 20) :
    (if raw <<< ex.toNat >>> ex.toNat = raw then raw <<< ex.toNat else -1) = scaled raw ex := by
  apply BitVec.eq_of_toNat_eq
  have result := Proof.saturatingShift raw ex.toNat cap
  dsimp only at result
  have fit : delayMicros raw.toNat ex.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide : wordMax < 2^64)
  rw [scaled,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,← result]
  split <;> rfl

variable {m t : Bytes} {x : Packet} {b : Buffers} {p : Profile} {xs ys : Slots}

theorem Packet.Valid.delayShift (valid : x.Valid b m) (g : Geometry p b)
    (bank : Working p b m t xs ys) : wordAt t (b.connection+2088) = x.exponent :=
  (bank.field (d := 2088) g (by decide)).trans valid.scale

theorem Geometry.exponentFit (g : Geometry p b) :
    (b.connection+2088).toNat + 8 ≤ 2^64 :=
  subvalid g.state (g.connHit (d := 2088) (by decide) (by decide))

end Quic.FrameAck.Registered

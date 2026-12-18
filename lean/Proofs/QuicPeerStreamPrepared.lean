import Proofs.QuicPeerStreamAgree
import Proofs.QuicPeerStreamInner

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {mem orig m y : Bytes} {k : Nat} {xs : List Nat}

structure Prepared (p : Profile) (r : Resources b orig) (k : Nat) (mem : Bytes) : Prop where
  owner : wordAt mem (b.localBase p) = BitVec.ofNat 64 r.layout.base.conn
  stream : wordAt mem (b.lookupOut p) = BitVec.ofNat 64 (4*k + initiator r)
  pending : wordAt mem (b.localBase p + 16) = 0

theorem localRead (g : Geometry p b) {d v : Nat} (room : d + 8 ≤ 24) (ok : v < 2^64)
    (w : wordAt mem (b.localBase p + BitVec.ofNat 64 d) = BitVec.ofNat 64 v) :
    readLE (view mem (b.localBase p)) d 8 = v := by
  have pos := offset_nat (r := ⟨b.localBase p,24⟩) (d := d) (w := 8)
    (subvalid g.stack (localInside g)) room (by decide)
  have h := congrArg BitVec.toNat w
  have small : readLE mem (b.localBase p + BitVec.ofNat 64 d).toNat 8 < 2^64 :=
    Quic.StreamDropRx.readLE_bound _ _ 8
  simp only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt ok] at h
  refine Eq.trans (Quic.StreamDropRx.readLE_agree ?_) h
  intro i _
  simp only [view,pos,Nat.add_assoc]

theorem Prepared.decode {r : Resources b orig} (h : Prepared p r k mem)
    (g : Geometry p b) (ok : k < 2^60) :
    StreamNew.decode (StreamNew.Registered.requestBytes mem (b.inner p)) =
      child r.layout (initiator r) k := by
  have bounds := r.input.bounds
  have own : r.layout.owner < 65536 := Nat.lt_trans bounds.ownerBound bounds.connBound
  have c : r.layout.base.conn < 2^64 := by
    simp only [StreamFree.Layout.conn,StreamNew.Layout.base,ConnAt.slotOffset,ConnAt.tableOffset,
      ConnAt.stride]
    omega
  have bit := initiatorBound r
  apply decodeWords (view mem (b.localBase p))
  · exact localRead g (by decide) c (by simpa using h.owner)
  · exact localRead g (by decide) (by omega) h.stream
  · exact localRead g (by decide) (by decide) h.pending

def Prepared.resources {r : Resources b orig} (h : Prepared p r k mem)
    (g : Geometry p b) (ok : k < 2^60) (heap : r.layout.base.table < b.extent)
    (v : View b mem m) (same : Agree b.extent (view m b.state) y)
    (d : Directory r.layout b.extent y xs) :
    StreamNew.Registered.Resources mem (b.inner p) :=
  ⟨r.layout,xs,heap,(((v.agree g).trans same).directory d).request (h.decode g ok)⟩

theorem streamID (r : Resources b orig) (ok : k < 2^60) :
    (BitVec.ofNat 64 k <<< 2) ||| BitVec.ofNat 64 (initiator r) =
      BitVec.ofNat 64 (4*k + initiator r) := by
  have bound := initiatorBound r
  have low : initiator r < 2^2 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show initiator r < 2^64 by omega),
    Nat.mod_eq_of_lt (show k <<< 2 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  omega

end Quic.PeerStream.Registered

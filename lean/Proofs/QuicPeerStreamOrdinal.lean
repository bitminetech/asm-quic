import Proofs.QuicPeerStreamFields

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
variable {p : Profile} {b : Buffers} {mem orig : Bytes}

def initiator (r : Resources b orig) := r.id.val % 2
def ordinal (r : Resources b orig) := r.id.val / 4
def param (r : Resources b orig) (d : Nat) :=
  readLE (view orig b.state) (r.layout.base.conn + d) 8
def connPtr (r : Resources b orig) := b.state + BitVec.ofNat 64 r.layout.base.conn

theorem ordinalBound (r : Resources b orig) : ordinal r < 2^60 := by
  have := r.id.isLt
  unfold ordinal; omega

theorem initiatorBound (r : Resources b orig) : initiator r < 2 := Nat.mod_lt _ (by decide)

theorem initiator_eq (r : Resources b orig) :
    BitVec.ofNat 64 r.id.val &&& 1 = BitVec.ofNat 64 (initiator r) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  change r.id.val % 2^64 &&& (2^1-1) = (r.id.val % 2) % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := r.id.isLt
  omega

theorem ordinal_eq (r : Resources b orig) :
    BitVec.ofNat 64 r.id.val >>> 2 = BitVec.ofNat 64 (ordinal r) := by
  apply BitVec.eq_of_toNat_eq
  have := r.id.isLt
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,ordinal]
  omega

theorem paramBound (r : Resources b orig) (d : Nat) :
    param r d < 2^64 := by
  unfold param
  exact Quic.StreamDropRx.readLE_bound _ _ 8

theorem View.paramField (h : View b mem orig) (g : Geometry p b) (r : Resources b orig)
    {d : Nat} (fit : d ≤ 2184) (align : d % 8 = 0) :
    Field b mem (connPtr r + BitVec.ofNat 64 d) (BitVec.ofNat 64 (param r d)) := by
  have low := r.input.bounds.root_fit
  have high := r.input.bounds.extent
  unfold StreamFree.Layout.root at low
  apply h.field g (d := r.layout.base.conn + d)
  · rw [connPtr,BitVec.ofNat_add,BitVec.add_assoc]
  · omega
  · omega

theorem wordLT {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (BitVec.ofNat 64 x < BitVec.ofNat 64 y) ↔ x < y := by
  change (BitVec.ofNat 64 x).toNat < (BitVec.ofNat 64 y).toNat ↔ _
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem wordNE {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y) ↔ x ≠ y := by
  simp only [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

end Quic.PeerStream.Registered

import Proofs.QuicPeerStreamCount

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {mem orig m y : Bytes} {xs : List Nat} {i : Nat}

theorem lastFields (a : Resources b orig) (g : Geometry p b)
    (v : View b mem m) (same : Agree b.extent (view m b.state) y)
    (dir : Directory a.layout b.extent y (i :: xs)) :
    Field b mem (connPtr a + 2184) (BitVec.ofNat 64 i) ∧
    Field b mem (b.state + 928) (BitVec.ofNat 64 a.layout.base.table) := by
  have d := same.directory dir
  have root := d.chain.front_eq
  have table := d.header.streamTable
  have low := dir.bounds.root_fit
  have high := dir.bounds.extent
  unfold StreamFree.Layout.root at low
  change readLE (view m b.state) (a.layout.base.conn + 2184) 8 = i at root
  change readLE (view m b.state) 928 8 = a.layout.base.table at table
  constructor
  · rw [← root]
    apply v.field g
    · rw [connPtr,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    · omega
    · omega
  · rw [← table]
    apply v.field g rfl _ (by decide)
    change 928 + 8 ≤ b.extent
    unfold fixedBytes at low
    omega

theorem slotEq (l : Layout) (i : Nat) :
    BitVec.ofNat 64 l.base.table + BitVec.ofNat 64 i * 352 =
      BitVec.ofNat 64 (l.base.slot i) := by
  rw [StreamFree.Layout.slot,StreamAt.slotOffset,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

end Quic.PeerStream.Registered

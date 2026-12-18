import Proofs.QuicPeerStreamFields

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
variable {p : Profile} {b : Buffers} {mem : Bytes}

def found (r : Resources b mem) :=
  StreamFind.first (BitVec.ofNat 64 r.id.val) (lookupSlots r)

theorem foundResult (r : Resources b mem) (g : Geometry p b)
    {slot : StreamFind.Slot} (h : found r = some slot) :
    StreamAt.result (lookupTable r) slot.index = BitVec.ofNat 64 (r.layout.base.slot slot.index.toNat) ∧
    BitVec.ofNat 64 (r.layout.base.slot slot.index.toNat) ≠ -1 := by
  obtain ⟨pre,post,eq,_⟩ := (StreamFind.first_hit _ (lookupSlots r) slot).mp h
  have member : slot ∈ lookupSlots r := by rw [eq]; simp
  have bound := StreamFind.linked_indices r.input.directory.valid.linked member
  have arena := arenaBounds r g
  have fit := r.input.bounds.slot_fit bound
  have size : b.state.toNat + b.extent ≤ 2^64 := g.state
  constructor
  · unfold StreamAt.result lookupTable
    rw [arena.table_word]; rfl
  · intro sentinel
    have bad : (BitVec.ofNat 64 (r.layout.base.slot slot.index.toNat)).toNat =
        18446744073709551615 := by rw [sentinel]; rfl
    rw [arena.slot_word bound] at bad
    omega

theorem lookupResult (r : Resources b mem) (g : Geometry p b) :
    let value := (lookupKey p b r.layout r.id r.members (view mem b.state)).word
    match found r with
    | none => value = -1
    | some slot => value = BitVec.ofNat 64 (r.layout.base.slot slot.index.toNat) ∧ value ≠ -1 := by
  change (match found r with
      | none => StreamFind.result (lookupTable r) (BitVec.ofNat 64 r.id.val) (lookupSlots r) = -1
      | some slot => StreamFind.result (lookupTable r) (BitVec.ofNat 64 r.id.val) (lookupSlots r) =
        BitVec.ofNat 64 (r.layout.base.slot slot.index.toNat) ∧
        StreamFind.result (lookupTable r) (BitVec.ofNat 64 r.id.val) (lookupSlots r) ≠ -1)
  unfold StreamFind.result
  unfold found
  cases h : StreamFind.first (BitVec.ofNat 64 r.id.val) (lookupSlots r) with
  | none => rfl
  | some slot =>
    obtain ⟨eq,ne⟩ := foundResult r g h
    exact ⟨eq,fun bad => ne (eq.symm.trans bad)⟩

end Quic.PeerStream.Registered

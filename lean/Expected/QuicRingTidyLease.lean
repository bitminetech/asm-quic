import Expected.QuicRingTidyContract

namespace Quic.RingTidy

def ContainsAccess (base size : Nat) (access : BitVec 64 × Nat) : Prop :=
  base ≤ access.1.toNat ∧ access.1.toNat + access.2 ≤ base + size

def WordLeaseExpected : Prop :=
  ∀ (metadata records : BitVec 64) (metadataExtent recordsExtent capacity head count : Nat),
    Layout metadata.toNat records.toNat metadataExtent recordsExtent capacity head count →
    (∀ off ∈ ([0, 8, 16] : List Nat),
      ContainsAccess metadata.toNat metadataExtent (metadata + BitVec.ofNat 64 off, 8)) ∧
    (∀ i, i < capacity →
      ContainsAccess records.toNat recordsExtent ((BitVec.ofNat 64 i <<< 7) + records + 16, 8))

end Quic.RingTidy

namespace Quic.RingTidy

def ReadWithin (metadata records : BitVec 64) (metadataExtent recordsExtent : Nat)
    (returnSlot : Option (BitVec 64)) (access : BitVec 64 × Nat) : Prop :=
  ContainsAccess metadata.toNat metadataExtent access ∨
  ContainsAccess records.toNat recordsExtent access ∨
  ∃ stack, returnSlot = some stack ∧ ContainsAccess stack.toNat 8 access

def WritesWithin (metadata : BitVec 64) (metadataExtent : Nat)
    (writes : List (BitVec 64 × Nat)) : Prop :=
  writes = [(metadata + 8, 8), (metadata + 16, 8)] ∧
  ∀ e ∈ writes, ContainsAccess metadata.toNat metadataExtent e

def AccessShape (metadata records : BitVec 64) (slots : List Nat)
    (returnSlot : Option (BitVec 64)) : List (BitVec 64 × Nat) :=
  [(metadata, 8), (metadata + 8, 8), (metadata + 16, 8)] ++
    slots.map (fun i => ((BitVec.ofNat 64 i <<< 7) + records + 16, 8)) ++
    returnSlot.toList.map (fun stack => (stack, 8))

def DataLeaseExpected : Prop :=
  ∀ (metadata records : BitVec 64) (metadataExtent recordsExtent capacity head count : Nat)
    (slots : List Nat) (returnSlot : Option (BitVec 64)),
    Layout metadata.toNat records.toNat metadataExtent recordsExtent capacity head count →
    (∀ i ∈ slots, i < capacity) →
    (∀ e ∈ AccessShape metadata records slots returnSlot,
      ReadWithin metadata records metadataExtent recordsExtent returnSlot e) ∧
    WritesWithin metadata metadataExtent [(metadata + 8, 8), (metadata + 16, 8)]

end Quic.RingTidy

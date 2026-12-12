import Reference.QuicConnAt
import EthLib.Base.ByteOrder

namespace Quic.ConnFind

/-- The eight bytes of a locally issued ID are compared in wire order. -/
abbrev ConnectionId := Vector UInt8 8

structure Slot where
  used : BitVec 32
  id : ConnectionId
  state : BitVec 64

/-- The index encoding for locally issued IDs is defined by the connection
    requirements and layout at asm-quic a2bf0899ae72a56fefe6741f53b6e987311c07b3.
    The first two wire bytes hold the slot index, least significant first. -/
def index (id : ConnectionId) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn (n := 2) fun i => id[i.val]'(by omega))

def doneState : BitVec 64 := 5

def lookup (table count : Nat) (slotAt : Nat → Slot)
    (length : BitVec 64) (id : ConnectionId) : Option Nat := do
  if length != 8 then none else
    let i := index id
    if i ≥ count then none else
      let slot := slotAt i
      if slot.used = 0 ∨ slot.id ≠ id ∨ slot.state = doneState then none
      else some (ConnAt.slotOffset table i)

/-- Zero offset represents absence. Both lookup outcomes complete the call. -/
def result (table count : Nat) (slotAt : Nat → Slot)
    (length : BitVec 64) (id : ConnectionId) : BitVec 64 × BitVec 64 :=
  (0, BitVec.ofNat 64 ((lookup table count slotAt length id).getD 0))

end Quic.ConnFind

import Reference.QuicConnAt
import EthLib.Base.ByteOrder

namespace Quic.ConnFindODCID

abbrev Word := BitVec 64
abbrev Bytes (n : Nat) := Vector UInt8 n

/-- ConnectionId as defined by the pinned portable layout. -/
structure ConnectionId where
  length : Bytes 8
  body : Bytes 24
  deriving DecidableEq

def ConnectionId.size (id : ConnectionId) : Nat :=
  EthLib.Base.ByteOrder.ofLE id.length

def ConnectionId.canonical (id : ConnectionId) : Prop :=
  id.size ≤ 20 ∧ ∀ i : Fin 24, id.size ≤ i.val → id.body[i] = 0

structure Query where
  id : ConnectionId
  socket : Word
  address : Bytes 32

structure Slot where
  used : BitVec 32
  role : Word
  state : Word
  socket : Word
  address : Bytes 32
  originalId : ConnectionId

/-- RFC 9000 §7.2 describes the original DCID of an Initial. The
    association key, table order and lifecycle gates come from the
    connection requirements and portable layout at asm-quic
    0cedcf869202e1006d8eac5d5ea04b60e22d1aeb. -/
def slotMatches (q : Query) (s : Slot) : Bool :=
  s.used != 0 && s.role != 0 && s.state == 1 &&
    s.socket == q.socket && s.originalId == q.id && s.address == q.address

/-- Slots are in increasing allocation index order, including empty slots. -/
def first (q : Query) (slots : List Slot) : Option Nat :=
  (slots.zipIdx.find? fun (slot, _) => slotMatches q slot).map Prod.snd

/-- A shortage leaves the output untouched. A miss publishes offset zero. -/
def result (capacity table : Nat) (q : Query) (slots : List Slot) : Word × Option Word :=
  if capacity < 32 then (1, none)
  else if q.id.size > 20 then (0, some 0)
  else
    let offset := (first q slots).map (ConnAt.slotOffset table)
    (0, some (BitVec.ofNat 64 (offset.getD 0)))

end Quic.ConnFindODCID

import EthLib.Base.ByteOrder

namespace Quic.AllocSlot

abbrev Bytes := Nat → UInt8

/-- Pinned asm-quic d42980514d3508c36aecca2a01b32d0af88a908c,
    docs/reference/node.md and include/state.inc. -/
def supportedStride (stride : Nat) : Prop := stride = 2520 ∨ stride = 352

def readLE (mem : Bytes) (base width : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun j : Fin width => mem (base + j.val))

def available (mem : Bytes) (stride index : Nat) : Bool :=
  readLE mem (index * stride + 4) 4 == 0

/-- A table-relative byte offset, including zero for a free first slot. -/
def select (mem : Bytes) (count stride : Nat) : Option Nat :=
  ((List.range count).find? (available mem stride)).map (fun index => index * stride)

def status (selected : Option Nat) : UInt64 :=
  if selected.isSome then 0 else 1

/-- The header consists of a wrapping generation and a 32-bit in-use word. -/
def liveHeader (generation address : Nat) : UInt8 :=
  (EthLib.Base.ByteOrder.toLE 4 ((generation + 1) % 4294967296)).getD address 0 +
    (if address = 4 then 1 else 0)

def byteAfter (mem : Bytes) (stride : Nat) (selected : Option Nat)
    (address : Nat) : UInt8 :=
  match selected with
  | none => mem address
  | some offset =>
    if offset ≤ address ∧ address < offset + stride then
      liveHeader (readLE mem offset 4) (address - offset)
    else mem address

end Quic.AllocSlot

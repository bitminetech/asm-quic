import Init

namespace Quic.Slot

abbrev Word := BitVec 64

/-- Internal table layouts from asm-quic 0a93349, `include/state.inc`
    and `quic_layout` in `asm/core/*/node.s`. -/
inductive TableKind where
  | connection
  | stream
  deriving DecidableEq

def TableKind.tableField : TableKind → Nat
  | .connection => 912
  | .stream => 928

def TableKind.countField (kind : TableKind) : Nat := kind.tableField + 8

def TableKind.stride : TableKind → Nat
  | .connection => 2520
  | .stream => 352

/-- A handle holds the unsigned slot index below the generation word. -/
def index (handle : Word) : Nat := (handle.setWidth 32).toNat

def generation (handle : Word) : BitVec 32 := (handle >>> 32).setWidth 32

structure Header where
  generation : BitVec 32
  inUse : BitVec 32

def slotOffset (table stride handle : Word) : Nat :=
  table.toNat + index handle * stride.toNat

def candidate (table stride handle : Word) : Word :=
  BitVec.ofNat 64 (slotOffset table stride handle)

/-- Lookup from the declared table projection. The handle may contain any
    bit pattern. A candidate header is consulted only for an in-range index. -/
def resolve (table count stride handle : Word) (header : Word → Header) : Option Word :=
  if index handle < count.toNat then
    let offset := candidate table stride handle
    let slot := header offset
    if slot.generation = generation handle ∧ slot.inUse ≠ 0 then some offset else none
  else none

def result (table count stride handle : Word) (header : Word → Header) : Word :=
  (resolve table count stride handle header).getD 0

/-- The caller obtains the native address at its own state base. -/
def pointer (state slot : Word) : Word := if slot = 0 then 0 else state + slot

/-- A borrowed table lies in a well-formed state of independently established
    accessible size. The offset is positive because zero represents no slot. -/
structure Layout (kind : TableKind) (state table count stride : Word) (size : Nat) : Prop where
  stateAligned : state.toNat % 8 = 0
  stateExtent : state.toNat + size ≤ 2 ^ 64
  tableAligned : table.toNat % 8 = 0
  tablePosition : 1480 ≤ table.toNat
  strideValue : stride.toNat = kind.stride
  tableExtent : table.toNat + count.toNat * stride.toNat ≤ size

end Quic.Slot

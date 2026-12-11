import Reference.QuicStreamAt

namespace Quic.StreamFind

abbrev Word := BitVec 64

def noneWord : Word := -1

structure Slot where
  index : Word
  id : Word
  deriving DecidableEq

/-- Logical order is the connection's head-to-tail order, independently of
    the location of live slots in the table. -/
def first (id : Word) (slots : List Slot) : Option Slot :=
  slots.find? fun slot => slot.id == id

def result (table id : Word) (slots : List Slot) : Word :=
  match first id slots with
  | none => noneWord
  | some slot => StreamAt.result table slot.index

def head : List Slot → Word
  | [] => noneWord
  | slot :: _ => slot.index

/-- The caller's read-only projection of the stream table. -/
structure Table where
  id : Word → Word
  next : Word → Word

inductive Links (table : Table) (count : Nat) : List Slot → Prop
  | empty : Links table count []
  | cons {slot : Slot} {tail : List Slot} :
      slot.index.toNat < count → slot.index ≠ noneWord →
      table.id slot.index = slot.id → table.next slot.index = head tail →
      Links table count tail → Links table count (slot :: tail)

/-- Distinct indices encode the finite acyclic list invariant. Their
    membership in the bounded table determines the maximum search length. -/
structure Valid (table : Table) (count : Nat) (slots : List Slot) : Prop where
  linked : Links table count slots
  acyclic : (slots.map Slot.index).Nodup
  lengthBound : slots.length ≤ count
  countBound : count ≤ 1048576

end Quic.StreamFind

import Init

namespace Quic.Action

/-- The action-list ByteList header occupies 24 bytes. Its count is in bytes. -/
def listHeader : Nat := 24

/-- The first two little-endian words of an action contain its size and kind. -/
def actionHeader : Nat := 16

structure Request where
  kind : BitVec 64
  size : Nat

def Admitted (extent count : Nat) (request : Request) : Prop :=
  listHeader + count ≤ extent ∧ count % 8 = 0 ∧
    actionHeader ≤ request.size ∧ request.size % 8 = 0

def byte (value : Nat) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (value >>> (8 * i))

def actionByte (request : Request) (index : Nat) : BitVec 8 :=
  if index < 8 then byte request.size index
  else if index < actionHeader then byte request.kind.toNat (index - 8)
  else 0

structure Commit where
  count : Nat
  offset : Nat
  request : Request

/-- Only sufficient capacity admits a new queued action. The offset is relative
to the list base. The action's kind is published as a value in the list. -/
def append (extent count : Nat) (request : Request) : Option Commit :=
  let offset := listHeader + count
  if offset + request.size ≤ extent then
    some ⟨count + request.size, offset, request⟩
  else none

def status (result : Option Commit) : BitVec 64 :=
  if result.isSome then 0 else 1

/-- The count field and the new action are the only state bytes that change. -/
def stateByte (before : Nat → BitVec 8) (result : Option Commit)
    (index : Nat) : BitVec 8 :=
  match result with
  | none => before index
  | some commit =>
    if 16 ≤ index ∧ index < 24 then byte commit.count (index - 16)
    else if commit.offset ≤ index ∧ index < commit.offset + commit.request.size then
      actionByte commit.request (index - commit.offset)
    else before index

def outputByte (result : Option Commit) (index : Nat) : Option (BitVec 8) :=
  result.map fun commit => byte commit.offset index

end Quic.Action

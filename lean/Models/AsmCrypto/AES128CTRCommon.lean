namespace Crypto.Baseline

abbrev Address := BitVec 64

structure Region where
  base : Address
  bytes : Nat

def Region.Valid (region : Region) : Prop :=
  region.base.toNat + region.bytes ≤ 2 ^ 64

def Region.Contains (region : Region) (address : Address) : Prop :=
  region.base.toNat ≤ address.toNat ∧ address.toNat < region.base.toNat + region.bytes

def Region.Disjoint (left right : Region) : Prop :=
  ∀ address, ¬(left.Contains address ∧ right.Contains address)

structure Authority where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

end Crypto.Baseline

namespace Crypto.Keccak256

def decodeSequence {Instr : Type} (decode : Array UInt8 → Option Instr) (width : Instr → Nat)
    (limit offset : Nat) : List (Array UInt8) → Option (List (Nat × Instr))
  | [] => if offset = limit then some [] else none
  | bytes :: rest => do
    let instr ← decode bytes
    guard (0 < width instr ∧ width instr = bytes.size)
    let tail ← decodeSequence decode width limit (offset + width instr) rest
    return (offset, instr) :: tail

def instructionAt {Instr : Type} (decoded : Option (List (Nat × Instr))) (offset : Nat) : Option Instr := do
  let instruction ← (← decoded).find? (fun entry => entry.1 == offset)
  return instruction.2

end Crypto.Keccak256

namespace Crypto.Keccak256

def byteLength (chunks : List (Array UInt8)) : Nat :=
  (chunks.flatMap Array.toList).length

abbrev CodeAddress := BitVec 64

def CodeLoaded (read : CodeAddress → UInt8) (base : CodeAddress) (chunks : List (Array UInt8)) : Prop :=
  ∀ offset < byteLength chunks,
    read (base + BitVec.ofNat 64 offset) = (chunks.flatMap Array.toList)[offset]!

def fetchBytes (read : CodeAddress → UInt8) (pc : CodeAddress) (count : Nat) : Array UInt8 :=
  ((List.range count).map fun i => read (pc + BitVec.ofNat 64 i)).toArray

end Crypto.Keccak256

namespace Crypto.Poly1305

abbrev Word := BitVec 64

end Crypto.Poly1305

namespace Crypto.Baseline

structure BorrowScope where
  shared : Address → Prop
  exclusive : Address → Prop

def BorrowScope.protected (scope : BorrowScope) (p : Address) : Prop :=
  scope.shared p ∨ scope.exclusive p

end Crypto.Baseline

namespace Crypto.HMACSHA256
open Crypto.Baseline

def stackRegion (sp : BitVec 64) (size : Nat) : Region :=
  ⟨sp - BitVec.ofNat 64 size, size⟩

end Crypto.HMACSHA256

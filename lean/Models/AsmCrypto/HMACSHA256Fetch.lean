import Models.AsmCrypto.HMACSHA256Image

namespace Crypto.HMACSHA256

def Routine.readLittle (routine : Routine) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun value i => do
    let byte ← routine.image[offset + i]?
    return value + byte.toNat * 256 ^ i) 0

abbrev Address := BitVec 64

def Routine.Loaded (routine : Routine) (base : Address) (read : Address → BitVec 8) : Prop :=
  ∀ i, i < routine.image.size → read (base + BitVec.ofNat 64 i) = routine.image[i]!.toBitVec

/-- Fetch only complete instructions and check the fetched bytes against the
linked image. Each ISA uses its decoder and its machine's actual fetch address. -/
def Routine.fetch {α : Type} (routine : Routine) (decode : Nat → Option α) (width : α → Nat)
    (base pc : Address) (read : Address → BitVec 8) : Option α := do
  let off := (pc - base).toNat
  guard (off < routine.image.size)
  let ins ← decode off
  guard (0 < width ins ∧ off + width ins ≤ routine.image.size)
  guard ((List.range (width ins)).all fun j =>
    read (pc + BitVec.ofNat 64 j) == routine.image[off + j]!.toBitVec)
  return ins

end Crypto.HMACSHA256

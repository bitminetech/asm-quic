import Models.AsmCrypto.HMACSHA256Image

namespace Crypto.HMACSHA256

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

theorem Routine.fetch_at {α : Type} (routine : Routine) (decode : Nat → Option α) (width : α → Nat)
    (base pc : Address) (read : Address → BitVec 8) (off : Nat) (ins : α)
    (loaded : routine.Loaded base read) (atPC : pc = base + BitVec.ofNat 64 off)
    (addressable : off < 2 ^ 64) (decoded : decode off = some ins)
    (positive : 0 < width ins) (within : off + width ins ≤ routine.image.size) :
    routine.fetch decode width base pc read = some ins := by
  have offset : (pc - base).toNat = off := by
    rw [atPC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt addressable]
  have start : off < routine.image.size := by omega
  have bytes : ∀ j, j < width ins →
      read (pc + BitVec.ofNat 64 j) = routine.image[off + j]!.toBitVec := by
    intro j hj
    rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add, loaded _ (by omega)]
  unfold Routine.fetch
  rw [offset]
  simp [guard, start, decoded, positive, within]
  rw [if_pos bytes]
  rfl

end Crypto.HMACSHA256

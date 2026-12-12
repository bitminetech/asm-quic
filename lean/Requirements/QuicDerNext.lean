import Reference.QuicDerNext

namespace Quic.DerNext

def byte (input : ByteArray) (i : Nat) : UInt8 := input[i]?.getD 0

/-- Width and content length for the canonical forms within the QUIC limit. -/
def lengthField (input : ByteArray) : Option (Nat × Nat) :=
  let first := (byte input 1).toNat
  let hi := (byte input 2).toNat
  let lo := (byte input 3).toNat
  if first < 128 then some (2, first)
  else if first = 129 ∧ 3 ≤ input.size ∧ 128 ≤ hi then some (3, hi)
  else if first = 130 ∧ 4 ≤ input.size ∧ 0 < hi then some (4, 256 * hi + lo)
  else none

/-- Independent requirements for the successful relative output. -/
def bounded (input : ByteArray) : Option Content := do
  let tag := byte input 0
  if input.size < 2 ∨ tag = 0 ∨ tag.toNat % 32 = 31 then none
  else
    let (start, len) ← lengthField input
    if input.size < start + len then none
    else some ⟨tag, start, start + len⟩

end Quic.DerNext

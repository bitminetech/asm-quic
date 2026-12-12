module

public import EthLib.Base.ByteOrder
public import EthLib.Serialization.Der

/-!
`Header` and `headerAt` extracted verbatim from
`EthLib/Serialization/Der.lean` at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec.
The existing separate extraction supplies `Error`.
-/

@[expose] public section

namespace EthLib.Serialization.Der

/-- The tag of one value, and where it lies in its input.

The value starts at `offset`, its contents at `start`, and it ends before `stop`. -/
structure Header where
  tag : UInt8
  offset : Nat
  start : Nat
  stop : Nat

/-- Read the low-tag-number tag and the length at offset `pos` (X.690 §§8.1.2, 8.1.3, 10.1).

The value must end by the offset `stop`, at most the size of the input.

A larger `stop` fails as truncated. -/
def headerAt (input : ByteArray) (pos stop : Nat) : Except Error Header := do
  -- A count of bytes in an error is relative to the bytes from `pos` to `stop`.
  --
  -- Only the length octets are copied, so a read costs at most 128 octets.
  let left := stop - pos
  -- §8.1.1.1: an encoding has at least one identifier octet and one length octet.
  if h : pos + 2 ≤ stop ∧ stop ≤ input.size then
    let tag := input[pos]
    let first := input[pos + 1]
    -- §8.1.2.2: one identifier octet, with the tag number from 0 to 30 in bits 5 to 1.
    --
    -- §8.1.2.4.1: bits 5 to 1 set to `11111` start a high tag number, which this reader rejects.
    --
    -- The octet 0x00 starts the end-of-contents octets of §8.1.5, never a value of DER.
    if tag.toNat % 32 = 31 ∨ tag = 0 then throw (.tag none tag)
    let (length, header) ←
      -- §8.1.3.4, short form: bit 8 is zero, and bits 7 to 1 give the length.
      if first.toNat < 128 then pure (first.toNat, 2)
      else do
        -- §8.1.3.5 b, long form: bits 7 to 1 of the initial octet count the subsequent octets.
        let count := first.toNat - 128
        -- §10.1: DER uses the definite form, so the indefinite form 0x80 of §8.1.3.6.1 is rejected.
        --
        -- §8.1.3.5 c: the initial octet 0xFF shall not be used.
        if count = 0 ∨ count = 127 then throw (.length first)
        if left - 2 < count then throw (.truncated (2 + count) left)
        -- §8.1.3.5: the subsequent octets give the length, unsigned, most significant octet first.
        let bytes := (input.extract (pos + 2) (pos + 2 + count)).data.toList
        match bytes with
        -- Unreachable: the count is at least 1, and the input holds that many octets after it.
        | [] => throw (.length first)
        | head :: _ =>
          -- §10.1: the length takes the minimum number of octets, so no leading zero octet.
          if head = 0 then throw (.length first)
          let length := EthLib.Base.ByteOrder.ofBE bytes
          -- §10.1 again: a length below 128 takes the short form.
          if length < 128 then throw (.length first)
          pure (length, 2 + count)
    -- §8.1.1.1 and §8.1.3.3: the contents octets follow the length octets, as many as it gives.
    if left < header + length then throw (.truncated (header + length) left)
    return ⟨tag, pos, pos + header, pos + header + length⟩
  else throw (.truncated 2 left)

end EthLib.Serialization.Der

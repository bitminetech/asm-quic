module

public import EthLib.Base.ByteOrder

@[expose] public section

namespace EthLib.Serialization.Der

/-- A malformed DER tag, length, value or trailing input.

A count of bytes is relative to the input of the read that failed. -/
inductive Error where
  /-- The input has `available` bytes, where the value needs at least `needed`. -/
  | truncated (needed available : Nat)
  /-- The tag `actual` is not allowed here.

  With `expected`, it is not that tag.

  Without, it is a high-number or zero tag, or outside the subset that validation reads. -/
  | tag (expected : Option UInt8) (actual : UInt8)
  /-- The length octets, which start with `first`, are not in the minimal definite form. -/
  | length (first : UInt8)
  /-- The content of a value is not a valid encoding of its type. -/
  | value
  /-- `count` bytes are left after the value. -/
  | trailing (count : Nat)
  deriving Repr, DecidableEq

/-- The DER INTEGER of a number below `2 ^ 256`, on the fewest content bytes (X.690 §8.3.2).

A larger number is first reduced modulo `2 ^ 256`. -/
def ecdsaInteger (n : Nat) : List UInt8 :=
  -- §8.3.2: the fewest octets, so `n mod 2 ^ 256` is written with no leading zero octet.
  let low := n % 256 ^ 32
  let bytes := (EthLib.Base.ByteOrder.toBE (EthLib.Base.ByteOrder.byteLength low) low).toList
  let bytes := match bytes with
    -- §8.3.1: zero is one contents octet, 0x00.
    | [] => [0]
    -- §8.3.3: two's complement, so a set bit 8 needs a 0x00 octet first to stay positive.
    | b :: _ => if b.toNat ≥ 128 then 0 :: bytes else bytes
  -- The identifier 0x02, then the short form length (§8.1.3.4), since there are at most 33 octets.
  [0x02, UInt8.ofNat bytes.length] ++ bytes

/-- The DER SEQUENCE of the two ECDSA scalars r and s. -/
def encodeEcdsaSignature (r s : Nat) : ByteArray :=
  -- RFC 3279 §2.2.3: `Ecdsa-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }`.
  let integers := ecdsaInteger r ++ ecdsaInteger s
  -- The identifier 0x30, then the short form length, since the two INTEGERs take at most 70 octets.
  ⟨([0x30, UInt8.ofNat integers.length] ++ integers).toArray⟩

/-- The two positive scalars below `2 ^ 256` of a strict DER ECDSA signature.

It serves every curve whose group order is at most `2 ^ 256`.

Each curve checks its own scalar ranges after this read. -/
def decodeEcdsaScalars (signature : ByteArray) : Option (Nat × Nat) :=
  match signature.data.toList with
  -- RFC 3279 §2.2.3: a SEQUENCE (0x30) whose first component is the INTEGER r (0x02).
  | 0x30 :: total :: 0x02 :: rLength :: rest =>
    -- The SEQUENCE spans the whole input, so no octet trails it.
    if total.toNat + 2 != signature.size then none
    else
      -- After the contents of r, the INTEGER s ends the SEQUENCE.
      match rest.drop rLength.toNat with
      | 0x02 :: sLength :: sBytes =>
        if sLength.toNat != sBytes.length then none
        else
          -- The contents read as unsigned numbers; the encoding below rejects any other reading.
          let r := EthLib.Base.ByteOrder.ofBE (rest.take rLength.toNat)
          let s := EthLib.Base.ByteOrder.ofBE sBytes
          -- EthLib's checks: `0 < r, s < 2^256`, as no ECDSA scalar is zero.
          --
          -- The input must be the DER encoding of `(r, s)`.
          --
          -- So a long form length, a redundant octet and a negative INTEGER are rejected.
          if 0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧ encodeEcdsaSignature r s = signature then
            some (r, s)
          else none
      | _ => none
  | _ => none

end EthLib.Serialization.Der

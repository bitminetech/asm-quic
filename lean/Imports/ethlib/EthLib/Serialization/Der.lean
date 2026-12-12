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

end EthLib.Serialization.Der

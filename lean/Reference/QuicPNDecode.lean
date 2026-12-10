/-!
Source extraction from EthLib commit c8ebfeda63e6603abb6e4db4531f2888bc6b49ec.
EthLib/Networking/Quic/Packet.lean SHA-256:
6a3b8e9a3868ff314d321b4895f2efe5b944395c6280d315d476e5c8c71380ac
EthLib/Networking/Quic/Wire.lean SHA-256:
299ad2a2aee0ee145c35b41988e06b537febbf59856eb29616a769c5fd011a17

The pinned Wire import closure reaches EthLib.Base.Bytes, which uses two
lemmas unavailable in Lean 4.29.1. The definitions below retain the source
terms of the packet decoder and its self-contained dependencies.
-/

namespace Quic.PNDecode.Pinned
inductive Error where
  /-- A field needs `needed` bytes, and only `available` are left.

  Before the first byte of an integer, `needed` is 1, the byte that selects its length. -/
  | truncated (needed available : Nat)
  /-- A connection ID has `length` bytes, more than `maximum` (§§17.2, 17.3.1).

  A long header carries the length; a short header takes it from the connection. -/
  | connectionIdLength (length maximum : Nat)
  /-- The fixed bit of the first byte `first` is 0 (§§17.2, 17.3.1). -/
  | fixedBit (first : UInt8)
  /-- The long header carries the version `version`, which is neither 0 nor 1 (§17.2). -/
  | version (version : Nat)
  /-- A reserved bit of the first byte `first` is set (§§17.2, 17.3.1). -/
  | reservedBits (first : UInt8)
  /-- A header length is too small for its fields, or an encoded header breaks a field bound. -/
  | packetLength
  /-- A truncated packet number cannot be expanded (Appendix A.3).

  The fields hold the truncated number, its width in bytes and the expected next number. -/
  | packetNumber (truncated width expected : Nat)
  /-- A frame breaks the format of its type, or a length is `2^62` or more (§§19, 20.1). -/
  | frameEncoding
  /-- A frame of type `type` is not allowed in its packet type (§12.4, Table 3). -/
  | protocolViolation (type : Nat)
  deriving Repr, DecidableEq
abbrev PacketNumberLength := Fin 4
def numberLength (width : PacketNumberLength) : Nat :=
  -- The length of the Packet Number field is the value of Packet Number Length plus one.
  width.val + 1
def decodePacketNumber (width : PacketNumberLength) (truncated : Nat) (expected : Nat) :
    Except Error Nat := do
  -- `pn_win = 1 << pn_nbits`, with 8 bits for each byte of the field.
  let window := 256 ^ numberLength width
  -- Not in Appendix A.3: the truncated number is below the window, else the call fails.
  --
  -- An expected number above `2^62` fails too, since it is one more than a packet number.
  if truncated ≥ window ∨ expected > 2 ^ 62 then
    throw (.packetNumber truncated (numberLength width) expected)
  -- `candidate_pn = (expected_pn & ~pn_mask) | truncated_pn`, with `pn_mask = pn_win - 1`.
  --
  -- The quotient form has its low bits 0, and `truncated_pn < pn_win`, so `|` is `+` here.
  let candidate := expected / window * window + truncated
  let result :=
    -- `candidate_pn <= expected_pn - pn_hwin and candidate_pn < (1 << 62) - pn_win`.
    --
    -- `pn_hwin = pn_win / 2` moves to the left side, so no natural number goes below zero.
    if candidate + window / 2 ≤ expected ∧ candidate < 2 ^ 62 - window then
      -- `return candidate_pn + pn_win`.
      candidate + window
    -- `candidate_pn > expected_pn + pn_hwin and candidate_pn >= pn_win`.
    else if candidate > expected + window / 2 ∧ candidate ≥ window then
      -- `return candidate_pn - pn_win`.
      candidate - window
    -- `return candidate_pn`.
    else candidate
  -- Not in Appendix A.3: a result of `2^62` or more is not a packet number (§12.3), and fails.
  if result < 2 ^ 62 then return result
  else throw (.packetNumber truncated (numberLength width) expected)
end Quic.PNDecode.Pinned

namespace Quic.PNDecode

def widthOfBits (bits : Nat) : Option Pinned.PacketNumberLength :=
  match bits with
  | 8 => some 0
  | 16 => some 1
  | 24 => some 2
  | 32 => some 3
  | _ => none

def expectedAfter (largest : BitVec 64) : Option Nat :=
  if largest = -1 then some 0
  else if largest.toNat < 2 ^ 62 then some (largest.toNat + 1)
  else none

inductive Result where
  | ok (number : Nat)
  | invalidArgument
  | invalidPacket
  deriving DecidableEq, Repr

def Result.status : Result → BitVec 64
  | .ok _ => 0
  | .invalidArgument => 2
  | .invalidPacket => 3

def decode (truncated bits largest : BitVec 64) : Result :=
  match widthOfBits bits.toNat, expectedAfter largest with
  | some width, some expected =>
    match Pinned.decodePacketNumber width truncated.toNat expected with
    | .ok result => .ok result
    | .error _ => .invalidPacket
  | _, _ => .invalidArgument

end Quic.PNDecode

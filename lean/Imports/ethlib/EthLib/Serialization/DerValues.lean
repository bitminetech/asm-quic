module

public import EthLib.Serialization.DerHeader

/-! Declarations extracted verbatim from EthLib/Serialization/Der.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Serialization.Der

/-- One low-tag-number DER value, including its original tag and length bytes. -/
structure Value where
  tag : UInt8
  content : ByteArray
  encoded : ByteArray

/-- The value that a header describes, with its contents and its whole encoding. -/
def Header.value (header : Header) (input : ByteArray) : Value :=
  ⟨header.tag, input.extract header.start header.stop, input.extract header.offset header.stop⟩

/-- Read the low-tag-number tag, length and value at offset `pos` (X.690 §§8.1.2, 8.1.3, 10.1).

It gives the value and the offset after it. -/
def readAt (input : ByteArray) (pos : Nat) : Except Error (Value × Nat) := do
  let header ← headerAt input pos input.size
  -- Only the value is cut from the input, so a read costs its own size, not the input's.
  return (header.value input, header.stop)

/-- Read one low-tag-number tag, length and value, and give the bytes after it.

It follows X.690 §§8.1.2, 8.1.3 and 10.1. -/
def read (input : ByteArray) : Except Error (Value × ByteArray) := do
  let (value, next) ← readAt input 0
  -- The bytes after the value, cut once.
  return (value, input.extract next input.size)

/-- Read one value of the expected tag. -/
def readTag (tag : UInt8) (input : ByteArray) : Except Error (Value × ByteArray) := do
  let (value, rest) ← read input
  -- The identifier octet must be the expected one.
  if value.tag = tag then return (value, rest) else throw (.tag (some tag) value.tag)

/-- Read exactly one value, without trailing bytes. -/
def exact (tag : UInt8) (input : ByteArray) : Except Error Value := do
  let (value, rest) ← readTag tag input
  -- No octet may follow the value.
  if rest.isEmpty then return value else throw (.trailing rest.size)

/-- Read the headers of the siblings from offset `pos` to offset `stop`, in order.

The offset `stop` is at most the size of the input, or a read fails as truncated. -/
def headers (input : ByteArray) (pos stop : Nat) : Except Error (List Header) :=
  go (stop - pos) pos []
where
  /-- Read the siblings from offset `pos`, each after the last, after the reversed `read`. -/
  go : Nat → Nat → List Header → Except Error (List Header)
    -- Unreachable: each read takes two bytes or more, so the fuel never runs out first.
    | 0, pos, read => if stop ≤ pos then .ok read.reverse else .error (.truncated 2 (stop - pos))
    | fuel + 1, pos, read =>
      -- §8.9.2, §8.10.2, §8.11.2 and §8.12.2: the contents are complete encodings, in turn.
      if stop ≤ pos then .ok read.reverse
      else match headerAt input pos stop with
        | .error e => .error e
        -- The loop is a tail call, so a long list of siblings takes no stack.
        | .ok header => go fuel header.stop (header :: read)

/-- Read siblings, with at most one value per input byte. -/
def children (input : ByteArray) : Except Error (List Value) := do
  let found ← headers input 0 input.size
  -- Each value is cut once from the input, never the bytes after it.
  return found.map (·.value input)

/-- Whether the octets of `input` from `i` to `j` come before those from `k` to `l`, or equal them.

Octets compare in turn, and a proper prefix comes first.

The offsets `j` and `l` are at most the size of the input. -/
def encodingLe (input : ByteArray) (i j k l : Nat) : Bool := go (j - i) i k
where
  /-- Compare from the offsets `i` and `k`, with `n` octets left in the first range. -/
  go : Nat → Nat → Nat → Bool
    -- The first range ends, so it is a prefix of the second, or equal to it.
    | 0, _, _ => true
    | n + 1, i, k =>
      -- The second range ends first, so it is a proper prefix of the first.
      if l ≤ k then false
      -- The first octets that differ decide.
      --
      -- Both offsets are within the input, so the default octet is never read.
      else
        let a := input[i]?.getD 0
        let b := input[k]?.getD 0
        if a < b then true
        else if b < a then false
        else go n (i + 1) (k + 1)

/-- Whether the encodings of the siblings come in ascending order (X.690 §11.6).

Each sibling is compared with the next only, since the order is transitive. -/
def ascending (input : ByteArray) : List Header → Bool
  | [] => true
  | first :: rest =>
    match rest with
    | [] => true
    | second :: _ =>
      encodingLe input first.offset first.stop second.offset second.stop && ascending input rest

/-- A DER INTEGER, rejecting redundant sign octets (X.690 §8.3). -/
def integer (value : Value) : Except Error Int := do
  -- The universal tag 2, primitive, as §8.3.1 asks.
  if value.tag != 2 then throw (.tag (some 2) value.tag)
  match value.content.data.toList with
  -- §8.3.1: one or more contents octets.
  | [] => throw .value
  | first :: rest =>
    match rest with
    -- §8.3.2: the bits of the first octet and bit 8 of the second are not all zero, nor all ones.
    | next :: _ =>
      if (first = 0 ∧ next.toNat < 128) ∨ (first = 255 ∧ 128 ≤ next.toNat) then
        throw .value
    | [] => pure ()
    -- §8.3.3: two's complement, so the unsigned value minus `256^k` for `k` octets.
    --
    -- That holds when bit 8 of the first octet is 1.
    let n := EthLib.Base.ByteOrder.ofBE value.content.data.toList
    return if first.toNat < 128 then Int.ofNat n
      else Int.ofNat n - Int.ofNat (256 ^ value.content.size)

/-- A nonnegative DER INTEGER. -/
def natural (value : Value) : Except Error Nat := do
  let n ← integer value
  -- EthLib's restriction, not X.690's: the INTEGER is not negative.
  if n < 0 then throw .value else return n.toNat

/-- DER BOOLEAN uses one byte, 00 or FF (X.690 §11.1). -/
def boolean (value : Value) : Except Error Bool := do
  -- §8.2.1: the universal tag 1, primitive, with a single contents octet.
  if value.tag != 1 then throw (.tag (some 1) value.tag)
  match value.content.data.toList with
  -- §8.2.2: FALSE is the octet zero.
  | [0] => return false
  -- §11.1: TRUE has all eight bits set to one.
  | [255] => return true
  | _ => throw .value

/-- An octet-aligned BIT STRING, used for certificate keys and signatures (RFC 5280 §4.1). -/
def bitString (value : Value) : Except Error ByteArray := do
  -- The universal tag 3, primitive, as §10.2 asks of DER.
  if value.tag != 3 then throw (.tag (some 3) value.tag)
  match value.content.data.toList with
  -- §8.6.2.2: the initial octet counts the unused bits of the last octet.
  --
  -- EthLib reads only whole octets, so that count must be 0.
  | 0 :: bytes => return ⟨bytes.toArray⟩
  | _ => throw .value

/-- Validate minimal base-128 OBJECT IDENTIFIER components (X.690 §8.19). -/
def oid (value : Value) : Except Error ByteArray := do
  -- §8.19.1: the universal tag 6, primitive.
  if value.tag != 6 then throw (.tag (some 6) value.tag)
  -- §8.19.3: at least one subidentifier, one less than the two or more components.
  if value.content.isEmpty then throw .value
  -- §8.19.2: bit 8 is zero on the last octet of a subidentifier, and one on each octet before.
  --
  -- §8.19.2: the fewest octets, so the leading octet of a subidentifier is never 0x80.
  let atStart ← value.content.data.toList.foldlM
    (fun (atStart : Bool) byte => do
      if atStart ∧ byte = 128 then throw .value
      return byte.toNat < 128) true
  -- The last octet ends a subidentifier.
  if atStart then return value.content else throw .value

/-- Validate BIT STRING unused bits, also of an implicitly tagged value (X.690 §§8.6.2, 11.2.1). -/
def validBits (content : ByteArray) : Except Error Unit := do
  match content.data.toList with
  -- §8.6.2: the contents start with an initial octet.
  | [] => throw .value
  | unused :: bytes =>
    -- §8.6.2.2: the initial octet counts the unused bits of the last octet, from zero to seven.
    if 7 < unused.toNat then throw .value
    match bytes.getLast? with
    -- §8.6.2.3: an empty bitstring has no subsequent octets, and an initial octet of zero.
    | none => if unused = 0 then pure () else throw .value
    -- §11.2.1: each unused bit of the last octet is zero, so the octet is a multiple of `2^unused`.
    | some last =>
      if last.toNat % (2 ^ unused.toNat) = 0 then pure () else throw .value

/-- Validate a Unicode scalar in a fixed-width ASN.1 character string. -/
def unicodeScalar (n : Nat) : Bool :=
  -- At most 0x10FFFF, and outside the surrogates 0xD800 to 0xDFFF.
  n ≤ 0x10ffff && !(0xd800 ≤ n && n ≤ 0xdfff)

/-- Validate BMPString or UniversalString code units (X.690 §8.23). -/
def fixedString (width : Nat) (bytes : List UInt8) : Bool :=
  -- §8.23.7 and §8.23.8: each character takes `width` octets, 4 or 2, read most significant first.
  let state := bytes.foldl (fun (state : Nat × Nat × Bool) byte =>
    let n := state.2.1 * 256 + byte.toNat
    if state.1 + 1 = width then (0, 0, state.2.2 && unicodeScalar n)
    else (state.1 + 1, n, state.2.2)) (0, 0, true)
  -- The octets form whole characters, and each character is a Unicode scalar.
  state.1 == 0 && state.2.2

/-- Validate one value of the certificate subset that has no components.

Every other tag is rejected, among them the constructed strings that X.690 §10.2 forbids. -/
def primitive (value : Value) : Except Error Unit :=
  match value.tag.toNat with
  -- BOOLEAN, §8.2 and §11.1.
  | 1 => do let _ ← boolean value; pure ()
  -- INTEGER, §8.3.
  | 2 => do let _ ← integer value; pure ()
  -- BIT STRING, §8.6.2 and §11.2.1, primitive as §10.2 asks.
  | 3 => validBits value.content
  -- OCTET STRING, §8.7.2: any contents octets, primitive as §10.2 asks.
  | 4 => pure ()
  -- NULL, §8.8.2: no contents octets.
  | 5 => if value.content.isEmpty then pure () else throw .value
  -- OBJECT IDENTIFIER, §8.19.
  | 6 => do let _ ← oid value; pure ()
  -- UTF8String, §8.23.10: the UTF-8 octets of ISO/IEC 10646, Annex D.
  | 12 => if (String.fromUTF8? value.content).isSome then pure () else throw .value
  -- PrintableString: the letters, the digits, the space and `' ( ) + , - . / : = ?`.
  --
  -- X.680 §41.4, Table 10, lists those characters.
  | 19 =>
    if value.content.data.toList.all (fun byte =>
      (48 ≤ byte.toNat && byte.toNat ≤ 57) ||
      (65 ≤ byte.toNat && byte.toNat ≤ 90) ||
      (97 ≤ byte.toNat && byte.toNat ≤ 122) ||
      ([32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63] : List UInt8).contains byte)
    then pure () else throw .value
  -- IA5String: X.680 Table 8 gives registers 1 and 6, SPACE and DELETE, so octets below 0x80.
  | 22 =>
    if value.content.data.toList.all (fun b => b.toNat < 128) then pure ()
    else throw .value
  -- UniversalString, §8.23.7: four octets per character.
  | 28 => if fixedString 4 value.content.data.toList then pure () else throw .value
  -- BMPString, §8.23.8: two octets per character.
  | 30 => if fixedString 2 value.content.data.toList then pure () else throw .value
  | _ => throw (.tag none value.tag)

/-- Read the components of a SEQUENCE or a SET of tag `tag`, from offset `start` to `stop`.

The components of a SET OF must also come in ascending order (X.690 §11.6). -/
def components (input : ByteArray) (tag : UInt8) (start stop : Nat) :
    Except Error (List Header) := do
  -- §8.9.2, §8.10.2, §8.11.2 and §8.12.2: the contents are complete encodings, in turn.
  let found ← headers input start stop
  -- §11.6: the components of a SET OF appear in ascending order, compared as octet strings.
  --
  -- No encoding is a proper prefix of another, so the zero padding of §11.6 never decides.
  --
  -- The tag 0x31 also marks a SET, whose components §10.3 orders by their tags instead.
  --
  -- EthLib asks the order of §11.6 of every value of that tag.
  if tag = 49 ∧ ascending input found = false then throw .value
  return found

/-- Validate the certificate subset of DER values, including values inside a Name.

Every other tag, primitive or constructed, is rejected.

X.690 §§8.2–8.12, 8.19, 8.23 and 11 fix these encodings.

The walk reads offsets into the contents, and cuts out each primitive value once. -/
def validate (value : Value) : Except Error Unit :=
  -- SEQUENCE, SEQUENCE OF, SET and SET OF, constructed (§8.9.1, §8.10.1, §8.11.1, §8.12.1).
  if value.tag = 48 ∨ value.tag = 49 then do
    let found ← components value.content value.tag 0 value.content.size
    walk value.content (value.content.size + 1) found
  else primitive value
where
  /-- Validate the values that remain, first to last, each one's components before the next. -/
  walk (input : ByteArray) : Nat → List Header → Except Error Unit
    | _, [] => .ok ()
    -- Unreachable: each value takes two octets or more, so the fuel never runs out first.
    | 0, _ :: _ => .error .value
    | fuel + 1, header :: rest =>
      if header.tag = 48 ∨ header.tag = 49 then
        match components input header.tag header.start header.stop with
        | .error e => .error e
        -- The components go before the values that remain, so the walk keeps the order.
        --
        -- The walk is a tail call, so a deep nesting takes no stack.
        | .ok found => walk input fuel (found ++ rest)
      else
        match primitive (header.value input) with
        | .error e => .error e
        | .ok () => walk input fuel rest

end EthLib.Serialization.Der

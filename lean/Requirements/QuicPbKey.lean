import Reference.QuicPbKey

namespace Quic.PbKey

def byte (input : List UInt8) (i : Nat) : UInt8 := input[i]?.getD 0

/-- The observable control path uses only the extent and the four header bytes. -/
inductive Route where
  | short | typeTag | typeVarint | dataTag | dataVarint | dataExtent | accepted
  deriving DecidableEq

def route (n : Nat) (key type data length : UInt8) : Route :=
  if n < 4 then .short
  else if key.toNat ≠ 8 then .typeTag
  else if ¬ type.toNat < 128 then .typeVarint
  else if data.toNat ≠ 18 then .dataTag
  else if ¬ length.toNat < 128 then .dataVarint
  else if n - 4 ≠ length.toNat then .dataExtent
  else .accepted

def required (n : Nat) (key type data length : UInt8) :
    BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match route n key type data length with
  | .accepted => (0, some (BitVec.ofNat 64 type.toNat, 4, BitVec.ofNat 64 length.toNat))
  | _ => (2, none)

def headerResult (input : List UInt8) :=
  required input.length (byte input 0) (byte input 1) (byte input 2) (byte input 3)

end Quic.PbKey

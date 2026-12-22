import Reference.QuicExpandLabel

namespace Quic.DeriveKeys

inductive Part where
  | key
  | iv
  | hp
  deriving DecidableEq, Repr

def Part.label : Part → List UInt8
  | .key => [0x71,0x75,0x69,0x63,0x20,0x6b,0x65,0x79] -- quic key
  | .iv => [0x71,0x75,0x69,0x63,0x20,0x69,0x76] -- quic iv
  | .hp => [0x71,0x75,0x69,0x63,0x20,0x68,0x70] -- quic hp

def Part.length : Part → Nat
  | .iv => 12
  | _ => 16

def Part.start : Part → Nat
  | .key => 0
  | .iv => 16
  | .hp => 32

def Part.literal : Part → Nat
  | .key => 0
  | .iv => 8
  | .hp => 15

def labels := Part.key.label ++ Part.iv.label ++ Part.hp.label

def request (secret : List UInt8) (p : Part) : Quic.ExpandLabel.Input :=
  ⟨secret,p.label,[],p.length⟩

def derive (secret : List UInt8) (p : Part) :=
  Quic.ExpandLabel.reference (request secret p)

/-- PacketKeys contains a 12-byte IV in a 16-byte slot. -/
def reference (secret : List UInt8) : List UInt8 :=
  derive secret .key ++ derive secret .iv ++ [0,0,0,0] ++ derive secret .hp

end Quic.DeriveKeys

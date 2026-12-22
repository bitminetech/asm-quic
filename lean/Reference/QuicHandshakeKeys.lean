import Reference.QuicDeriveSecret
import Reference.QuicInstallKeys
import Reference.QuicHkdfExtract

namespace Quic.HandshakeKeys

structure Input where
  role : BitVec 64
  flags : BitVec 64
  shared : List UInt8
  transcript : ByteArray

def Valid (x : Input) :=
  (x.role = 0 ∨ x.role = 1) ∧ x.shared.length = 32 ∧ x.transcript.size ≤ 7440

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

def Side.label : Side → List UInt8
  | .client => "c hs traffic".toUTF8.toList
  | .server => "s hs traffic".toUTF8.toList

/-- RFC 8448 §3 no-PSK derived salt and the SHA-256 digest of the empty transcript. -/
def salt : List UInt8 :=
  [0x6f,0x26,0x15,0xa1,0x08,0xc7,0x02,0xc5,0x67,0x8f,0x54,0xfc,0x9d,0xba,0xb6,0x97,
   0x16,0xc0,0x76,0x18,0x9c,0x48,0x25,0x0c,0xeb,0xea,0xc3,0x57,0x6c,0x36,0x11,0xba]

def emptyHash : List UInt8 :=
  [0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
   0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55]

def derivedLabel := "derived".toUTF8.toList

def handshake (x : Input) := Quic.HkdfExtract.reference (some salt) (some x.shared)

def request (x : Input) (d : Side) : Quic.DeriveSecret.Input :=
  ⟨handshake x,d.label,x.transcript⟩

def traffic (x : Input) (d : Side) := (Quic.DeriveSecret.reference (request x d)).secret

def install (x : Input) : Quic.InstallKeys.Input :=
  ⟨.handshake,x.role,traffic x .client,traffic x .server,x.flags⟩

def current (x : Input) := Quic.InstallKeys.reference (install x)

def expansion (x : Input) : Quic.ExpandLabel.Input :=
  ⟨handshake x,derivedLabel,emptyHash,32⟩

def seed (x : Input) := Quic.ExpandLabel.reference (expansion x)

structure Result where
  secret : List UInt8
  digest : List UInt8
  client : List UInt8
  server : List UInt8
  flags : BitVec 64
  keys : List UInt8
  master : List UInt8

def reference (x : Input) : Result :=
  ⟨handshake x,Quic.MessageHash.hashed x.transcript,traffic x .client,traffic x .server,
   (current x).flags,(current x).keys,Quic.HkdfExtract.reference (some (seed x)) none⟩

end Quic.HandshakeKeys

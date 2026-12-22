import Reference.QuicMessageHash
import Reference.QuicExpandLabel

namespace Quic.DeriveSecret

structure Input where
  secret : List UInt8
  label : List UInt8
  transcript : ByteArray

def Admitted (x : Input) :=
  x.secret.length = 32 ∧ x.label.length ≤ 32 ∧ x.transcript.size ≤ 7440

def expandInput (x : Input) : Quic.ExpandLabel.Input :=
  ⟨x.secret, x.label, Quic.MessageHash.hashed x.transcript, 32⟩

structure Result where
  digest : List UInt8
  secret : List UInt8

def reference (x : Input) : Result :=
  ⟨Quic.MessageHash.hashed x.transcript, Quic.ExpandLabel.reference (expandInput x)⟩

end Quic.DeriveSecret

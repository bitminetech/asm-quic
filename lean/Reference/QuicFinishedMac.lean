import Reference.QuicMessageHash
import Reference.QuicExpandLabel

namespace Quic.FinishedMac

structure Input where
  secret : List UInt8
  transcript : ByteArray

def Valid (x : Input) := x.secret.length = 32 ∧ x.transcript.size ≤ 7440

def label := "finished".toUTF8.toList

def expansion (x : Input) : Quic.ExpandLabel.Input := ⟨x.secret,label,[],32⟩

def key (x : Input) := Quic.ExpandLabel.reference (expansion x)

def digest (x : Input) := Quic.MessageHash.hashed x.transcript

structure Result where
  digest : List UInt8
  mac : List UInt8

/-- TLS 1.3 Finished authenticates the transcript hash with a separately
    expanded key. The label expansion uses an empty context. -/
def reference (x : Input) : Result :=
  ⟨digest x, (CryptoEth.Cryptography.Hash.Hmac.hmac32
    ⟨(key x).toArray⟩ ⟨(digest x).toArray⟩).toList⟩

end Quic.FinishedMac

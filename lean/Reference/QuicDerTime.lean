import EthLib.Networking.Libp2p.TlsTime

namespace Quic.DerTime

open EthLib.Networking.Libp2p.Tls

/-- The tag and content slice of a bounded DER value. -/
structure Input where
  tag : UInt8
  content : List UInt8

/-- A valid signed time of -1 must remain distinguishable from an error. -/
structure Result where
  valid : BitVec 64
  seconds : BitVec 64
  deriving DecidableEq

def reject : Result := ⟨0,0⟩

def encode : Except TlsCertError Int → Result
  | .ok t => ⟨1,BitVec.ofInt 64 t⟩
  | .error _ => reject

def reference (x : Input) : Result :=
  encode (readTime ⟨x.tag,⟨x.content.toArray⟩,⟨#[]⟩⟩)

def status : BitVec 64 := 0

end Quic.DerTime

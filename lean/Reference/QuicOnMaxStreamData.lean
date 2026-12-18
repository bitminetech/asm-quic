import Reference.QuicPeerStream

namespace Quic.OnMaxStreamData

open Quic.HeapAlloc
open EthLib.Networking.Quic (Varint)
open EthLib.Networking.Quic.Frame (Frame)

abbrev Outcome := PeerStream.Outcome

/-- ETHLIB supplies the decoded frame. The transport directory and the credit
    field at slot byte 120 follow asm-quic 175c61ce327d1833df250640d3c5a8a30013df43.
    RFC 9000 §§4.1 and 19.10 make credit monotone. -/
def credit (out : Outcome) (maximum : Varint) : Nat :=
  max (readLE out.arena (out.offset + 120) 8) maximum.val

def increase (out : Outcome) (maximum : Varint) : Outcome :=
  if out.offset = 0 then out
  else {out with arena := (Write.mk (out.offset + 120) 8 (credit out maximum)).apply out.arena}

def reference (l : PeerStream.Layout) (m : Bytes) (xs : List Nat) (id maximum : Varint) :
    Outcome :=
  increase (PeerStream.reference l m xs id) maximum

def frame (id maximum : Varint) : Frame := .maxStreamData id maximum

def status : BitVec 64 := 0

end Quic.OnMaxStreamData

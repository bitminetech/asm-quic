import Expected.QuicOnClientHelloRegions
import Reference.QuicOnClientHello

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE Write)

def sentRetry (b : Buffers) (m : Bytes) : Bool :=
  (BitVec.ofNat 64 (readLE m (b.tls+16).toNat 8)) != 0

def groupWord : Selection → Address
  | .accept key => BitVec.ofNat 64 key.group
  | .retry group => BitVec.ofNat 64 group

/-- The server flight reconstructs the borrowed key from the connection
    state base. A retry retains neither an address nor a key length. -/
def keyWord (b : Buffers) : Selection → Address
  | .accept key => b.start + BitVec.ofNat 64 key.offset - b.stateBase
  | .retry _ => 0

def lengthWord : Selection → Address
  | .accept key => BitVec.ofNat 64 key.count
  | .retry _ => 0

def selectedBytes (b : Buffers) (m : Bytes) (choice : Selection) : Bytes :=
  let group := (Write.mk (b.tls+8).toNat 8 (groupWord choice).toNat).apply m
  let key := (Write.mk (b.tls+632).toNat 8 (keyWord b choice).toNat).apply group
  (Write.mk (b.tls+640).toNat 8 (lengthWord choice).toNat).apply key

end Quic.OnClientHello.Registered

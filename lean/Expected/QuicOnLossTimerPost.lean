import Expected.QuicOnLossTimerRegions
import Expected.QuicCryptoUnackedContract
import Requirements.QuicSetLossTimerRFC9002
import Reference.QuicOnLossTimer

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile)

/-- Decoder for buffer offsets, including the unacknowledged CRYPTO cursor. -/
def atWord (m : Bytes) (v : Address) : Address := BitVec.ofNat 64 (readLE m v.toNat 8)

def storeWord (m : Bytes) (v x : Address) := (Write.mk v.toNat 8 x.toNat).apply m

def cursor (p : Buffers) (q : Space) := spaceBase p.connection q + 384
def backoffAddr (p : Buffers) := p.connection + 2296

structure SentRing where
  base : Nat
  capacity : Nat
  head : Nat
  count : Nat
  slots : Nat → CryptoUnacked.Record

def SentRing.layout (r : SentRing) (p : Buffers) (pr : Profile) (q : Space) : CryptoUnacked.Layout :=
  ⟨p.state,p.extent,p.work pr,p.work pr + 16,p.conn,r.base,r.capacity,r.head,r.count,
    UInt8.ofNat q.id.toNat⟩

def SentRing.records (r : SentRing) :=
  CryptoUnacked.occupied r.head r.count r.capacity r.slots

def flagWord (p : Buffers) (m : Bytes) (q : Space) := atWord m (spaceBase p.connection q)
def sentWord (p : Buffers) (m : Bytes) (q : Space) := UInt64.ofNat (atWord m (cursor p q)).toNat

def probeFields (p : Buffers) (m : Bytes) (q : Space) (r : SentRing) :=
  requestProbe q (flagWord p m q) (atWord m (backoffAddr p)) (sentWord p m q) r.records

def posted (p : Buffers) (m : Bytes) (q : Space) :=
  storeWord m (spaceBase p.connection q) (flagWord p m q ||| 8)

def rewound (p : Buffers) (m : Bytes) (q : Space) (r : SentRing) :=
  if q = .application then posted p m q
  else storeWord (posted p m q) (cursor p q) (probeFields p m q r).sent.toBitVec

def probed (p : Buffers) (m : Bytes) (q : Space) (r : SentRing) :=
  storeWord (rewound p m q r) (backoffAddr p) (probeFields p m q r).count

end Quic.OnLossTimer.Registered

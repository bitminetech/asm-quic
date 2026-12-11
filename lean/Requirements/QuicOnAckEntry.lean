import Requirements.QuicOnAck

namespace Quic.OnAck

open Quic.Baseline (Region)

def requestSize : Nat := 32

structure Request where
  connectionOffset : Word
  space : Word
  count : Word
  delay : Word

def decodeRequest (read : Read) (request : Region) : Request :=
  ⟨regionWord request 0 read, regionWord request 8 read,
    regionWord request 16 read, regionWord request 24 read⟩

def Request.ack (r : Request) (read : Read) (ranges : Region) : Ack :=
  ⟨r.space.toNat, (List.range r.count.toNat).map (decodeRange read ranges), r.delay⟩

/-- The caller separately establishes the request extent and each borrowed
state allocation. The connection is decoded from a portable offset, never
from the contents of a preserved machine register. -/
structure EntryLayout (state : Word) (request : Region) (r : Regions)
    (layout : Layout r) (read : Read) : Prop where
  requestValid : request.Valid
  requestAligned : request.base.toNat % 8 = 0
  requestFits : requestSize ≤ request.size
  requestSeparate : (request :: r.all).Pairwise Region.Disjoint
  connectionWithinState :
    state.toNat + (decodeRequest read request).connectionOffset.toNat =
      r.connection.base.toNat
  clockWithinState : state.toNat + 0xd0 = r.clock.base.toNat
  validSpace : (decodeRequest read request).space.toNat ≤ 2
  exactCount : (decodeRequest read request).count.toNat = layout.rangeCount

theorem request_words_fit (state : Word) (request : Region) (r : Regions)
    (layout : Layout r) (read : Read) (entry : EntryLayout state request r layout read)
    (i : Nat) (h : i < 4) : 8 * i + 8 ≤ request.size := by
  have size := entry.requestFits
  unfold requestSize at size
  omega

theorem request_connection (state : Word) (request : Region) (r : Regions)
    (layout : Layout r) (read : Read) (entry : EntryLayout state request r layout read) :
    state + (decodeRequest read request).connectionOffset = r.connection.base := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, entry.connectionWithinState]
  exact Nat.mod_eq_of_lt r.connection.base.isLt

end Quic.OnAck

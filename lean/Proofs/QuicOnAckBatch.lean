import Proofs.QuicOnAckPostScan
import Proofs.QuicOnAckGoneKey
import Proofs.QuicOnAckCost

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)

/-- Public request and receipt fields decoded from the independent caller extents.
    Stream payloads, keys and unused allocation bytes are not part of this record. -/
structure Batch where
  q : Request
  k : SpaceID
  ranges : List Range
  hist : List Receipt
  ring : Ring
  rows : List Receipt

namespace Batch

variable (d : Batch) (b : Buffers) (m : Bytes)

def updated := (decision b d.q d.k m).update b m d.k

def marked :=
  let u := d.updated b m
  markRows d.q.space d.ranges u (historyBase b u) d.hist

def evidence :=
  let top := largest b m
  let z : Evidence := ⟨(decision b d.q d.k m).flags,none⟩
  d.rows.foldl (reportSent d.q d.ranges top) (scanReceipts d.q.space top d.ranges d.hist z)

def retired (u : Bytes) :=
  Retiring b d.q d.ranges d.ring d.rows (d.marked b m) d.rows.length u

def budget (d : Batch) (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input) :=
  640 + d.hist.length * (29 + 12*d.ranges.length) + d.rows.length * visitLimit b d.ranges +
    recoveryLimit p b x d.rows.length

/-- Byte reference for the ACK transaction. The two relations are the
    registered frame retirement and loss detection effects. -/
def result (x : DetectLoss.Expected.Input) (out : Bytes) : Prop :=
  if d.q.count = 0 then out = m else
    ∃ u, d.retired b m u ∧ PostScan b d.q d.ring d.rows.length x (snapshot b m) (d.evidence b m) u out

structure Storage (d : Batch) (p : Profile) (b : Buffers) (m : Bytes)
    (x : DetectLoss.Expected.Input) : Prop where
  fit : 16 ≤ b.rangeExtent
  first : d.k.call = .choose
  space : d.q.space = d.k.value
  pairs : Ranges b d.q m 0 d.ranges
  history : Table b (d.updated b m) d.hist
  sent : SentStorage b d.q d.ranges d.ring d.rows (d.marked b m)
  later : ∀ u, d.retired b m u → PostStorage p b d.q d.ring x (d.evidence b m) u

def Valid (d : Batch) (p : Profile) (b : Buffers) (m : Bytes) (x : DetectLoss.Expected.Input) :=
  Arguments b m d.q ∧ (d.q.count ≠ 0 → d.Storage p b m x)

structure Agrees (d : Batch) (p : Profile) (b : Buffers) (m t : Bytes)
    (x y : DetectLoss.Expected.Input) : Prop where
  first : decision b d.q d.k m = decision b d.q d.k t
  high : largest b m = largest b t
  records : sent b (d.updated b m) = sent b (d.updated b t)
  trailer : trailer b (d.updated b m) = trailer b (d.updated b t)
  base : historyBase b (d.updated b m) = historyBase b (d.updated b t)
  top : largest b (d.updated b m) = largest b (d.updated b t)
  visits : SameCalls p b d.q d.ranges d.ring d.rows (d.marked b m) (d.marked b t)
  after : ∀ u v, d.retired b m u → d.retired b t v →
    PostAgrees p b d.q d.ring d.rows.length x y (snapshot b m) (snapshot b t) (d.evidence b m) u v

theorem stamped : hasStamp (d.evidence b m) :=
  scanStamp _ _ _ _ _ _

theorem Agrees.evidenceEq {d : Batch} {p : Profile} {b : Buffers} {m t : Bytes}
    {x y : DetectLoss.Expected.Input} (h : d.Agrees p b m t x y) :
    d.evidence b m = d.evidence b t := by
  unfold evidence
  rw [h.high,h.first]

end Batch
end Quic.OnAck.Registered

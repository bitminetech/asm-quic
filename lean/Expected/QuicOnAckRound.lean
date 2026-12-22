import Expected.QuicOnAckOverlay

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
def markSlot (b : Buffers) (r : Ring) (i : Nat) (row : Receipt) (m : Bytes) :=
  batchMark m (slotPtr b r i) row

def reportSent (q : Request) (rs : List Range) (top : Address) (z : Evidence) (row : Receipt) :=
  if row.newly q.space rs then row.acknowledged top z else z

def Visit (b : Buffers) (q : Request) (rs : List Range) (r : Ring) (i : Nat)
    (row : Receipt) (m t : Bytes) :=
  if row.newly q.space rs then
    ∃ out, t = overlay b (markSlot b r i row m) out ∧
      Retired b (r.slot i) (markSlot b r i row m) t
  else t = m

def budgetGone (b : Buffers) := 160 + 6 * (2240 + 2448 * b.extent)

inductive Retiring (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (rows : List Receipt) (m : Bytes) : Nat → Bytes → Prop where
  | start : Retiring b q rs r rows m 0 m
  | step {i row u t} (prior : Retiring b q rs r rows m i u)
      (atIndex : rows[i]? = some row) (effect : Visit b q rs r i row u t) :
      Retiring b q rs r rows m (i+1) t

end Quic.OnAck.Registered

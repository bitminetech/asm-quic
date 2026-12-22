import Expected.QuicOnAckRound
import Proofs.QuicOnAckRetirement

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)

def Called {α : Type} (count : α → Nat) (b : Buffers) (q : Request) (rs : List Range)
    (row : Receipt) (log : Option α) :=
  if row.newly q.space rs then ∃ c, log = some c ∧ count c ≤ budgetGone b else log = none

structure ReadySlot (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (n i : Nat) (row : Receipt) (m : Bytes) : Prop where
  view : RingView b m r n
  index : i < n
  node : NodeTable b m
  data : RowData b m (slotPtr b r i) row
  live : row.newly q.space rs → LiveRow row
  grant : row.newly q.space rs → Nonempty (FrameSupply b (r.slot i) (markSlot b r i row m))

theorem Visit.pairs {b q rs r i row m t} (h : Visit b q rs r i row m t)
    {p} (g : Geometry p b) (data : RowData b m (slotPtr b r i) row)
    (ranges : Ranges b q m 0 rs) (fit : 16 ≤ b.rangeExtent) :
    Ranges b q t 0 rs ∧ largest b t = largest b m := by
  unfold Visit at h
  split at h
  · obtain ⟨out,rfl,_⟩ := h
    exact afterRetirement g data ranges fit out
  rw [h]
  exact ⟨ranges,rfl⟩

end Quic.OnAck.Registered

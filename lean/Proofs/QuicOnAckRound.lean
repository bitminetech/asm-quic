import Proofs.QuicOnAckRetirement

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

inductive Retiring (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (rows : List Receipt) (m : Bytes) : Nat → Bytes → Prop where
  | start : Retiring b q rs r rows m 0 m
  | step {i row u t} (prior : Retiring b q rs r rows m i u)
      (atIndex : rows[i]? = some row) (effect : Visit b q rs r i row u t) :
      Retiring b q rs r rows m (i+1) t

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

import Proofs.QuicStreamLostCut

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open Quic.HeapAlloc.Registered (inside inside_offset)
variable {p : Profile} {j : Nat}

structure ScratchSlot (p : Profile) (j : Nat) : Prop where
  fit : j+8 ≤ frameSize p
  align : j % 8 = 0
  apart : ∀ i < saveCount p, Separate j (savePos p i)

theorem ScratchSlot.stack (h : ScratchSlot p j) : j+8 ≤ stackLimit p :=
  Nat.le_trans h.fit (Nat.sub_le _ _)

theorem ScratchSlot.within (h : ScratchSlot p j) (d : Data p) :
    inside (d.b.frame p) (slot d.b p j) 8 :=
  inside_offset (frameValid d) h.fit (by decide)

theorem ScratchSlot.top (h : ScratchSlot p j) (d : Data p) :
    (slot d.b p j).toNat + 8 ≤ 2^64 :=
  Nat.le_trans (h.within d).2 (frameValid d)

theorem ScratchSlot.even (h : ScratchSlot p j) (d : Data p) :
    (slot d.b p j).toNat % 8 = 0 :=
  slotAlign d (by have := h.stack;omega) h.align

theorem packetSlot (p : Profile) (j : Nat) (fit : j ≤ 16) (align : j % 8 = 0) :
    ScratchSlot p (argumentOffset p+j) := by
  refine ⟨?_,?_,?_⟩
  · have size : argumentOffset p + 24 ≤ frameSize p := by cases p <;> decide
    omega
  · have a : argumentOffset p % 8 = 0 := by cases p <;> decide
    omega
  · intro i hi
    cases p <;> simp only [saveCount,argumentOffset,savePos,Separate] at hi ⊢ <;> omega


end Quic.StreamLoss.Registered

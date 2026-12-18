import Proofs.QuicRecordSentHeader
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


variable {r : Bytes}


theorem flight_mask (h : Valid x) :
    decide (BitVec.ofNat 64 x.flags &&& 4 = 0) = !x.inFlight := by
  unfold Input.inFlight
  rcases h.flags with eq|eq|eq|eq <;> rw [eq] <;> decide

theorem elicit_mask (h : Valid x) :
    decide (BitVec.ofNat 64 x.flags &&& 2 = 0) = !x.eliciting := by
  unfold Input.eliciting
  rcases h.flags with eq|eq|eq|eq <;> rw [eq] <;> decide

theorem copiedPrior (h : Valid x) {i : Nat} (low : i + 8 ≤ x.ring)
    (away : i + 8 ≤ x.conn + 2216 ∨ x.conn + 2224 ≤ i) :
    readLE x.copied i 8 = readLE x.arena i 8 := by
  apply StreamDropRx.readLE_agree
  intro j hj
  have := h.recordRange
  unfold Input.copied Input.header Input.stamped Input.numbered Input.reserve Write.apply
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem flightRead (h : Valid x) :
    readLE x.copied (x.conn + 2224) 8 = x.flight :=
  copiedPrior h (by have := h.separate; omega) (.inr (Nat.le_refl _))

theorem accountedPrior (h : Valid x) {i : Nat} (low : i + 8 ≤ x.conn + 2216) :
    readLE x.accounted i 8 = readLE x.arena i 8 := by
  refine Eq.trans ?_ (copiedPrior h (by have := h.separate; omega) (.inl low))
  unfold Input.accounted
  split
  · apply StreamDropRx.readLE_agree
    intro j hj
    exact if_neg (by dsimp; omega)
  · rfl

end Quic.RecordSent.Registered

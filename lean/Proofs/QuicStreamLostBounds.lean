import Proofs.QuicStreamLostScratch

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

open HeapAlloc.Registered (inside)
variable {p : Profile} (d : Data p) {i w : Nat}

theorem Data.listRoom (fit : i+w ≤ 72) :
    (d.b.state+128 + BitVec.ofNat 64 i).toNat = d.b.state.toNat+128+i ∧
      inside d.b.ram (d.b.state+128 + BitVec.ofNat 64 i) w := by
  have b := d.slotFits
  have eq : (d.b.state+128 + BitVec.ofNat 64 i).toNat = d.b.state.toNat+128+i := by
    rw [BitVec.toNat_add,d.listBase,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨eq,?_⟩
  simp only [inside,Buffers.ram,eq]
  omega

theorem Data.inputRoom (fit : i+w ≤ 24) :
    (d.b.arg p + BitVec.ofNat 64 i).toNat = (d.b.arg p).toNat+i ∧
      inside (d.b.frame p) (d.b.arg p + BitVec.ofNat 64 i) w := by
  obtain ⟨lo,hi,_⟩ := d.argBounds
  have e := d.stackBase
  have eq : (d.b.arg p + BitVec.ofNat 64 i).toNat = (d.b.arg p).toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨eq,?_⟩
  simp only [inside,eq]
  change _ ∧ _ ≤ (d.b.frame p).base.toNat + frameSize p
  omega


end Quic.StreamLoss.Registered

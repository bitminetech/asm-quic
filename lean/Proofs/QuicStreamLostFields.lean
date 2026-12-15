import Proofs.QuicStreamLostPacket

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

open Quic.HeapAlloc.Registered (inside offset_nat inside_offset)
open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)
variable {p : Profile} {d : Data p} {m data : ByteMemory} {saved : Nat → Address} {n : Nat}

structure WordAt (d : Data p) (m : ByteMemory) (a x : Address) : Prop where
  grant : inside d.b.ram a 8 ∨ inside d.b.input a 8
  aligned : a.toNat % 8 = 0
  bound : a.toNat + 8 ≤ 2^64
  value : readWord m a.toNat = x

theorem MemoryView.argField (h : MemoryView d saved d.m n m)
    (i : Nat) (x : Address) (fit : i+8 ≤ 24) (align : i%8 = 0)
    (eq : readWord d.m (d.b.request.toNat+i) = x) :
    WordAt d m (Offset d.b.request i) x := by
  have scope := inside_offset d.valid.request (d := i) (w := 8) fit (by decide)
  have addr : (Offset d.b.request i).toNat = d.b.request.toNat + i :=
    offset_nat d.valid.request fit (by decide : 0 < 8)
  refine ⟨.inr scope,?_,Nat.le_trans scope.2 d.valid.request,?_⟩
  · rw [addr];have := d.valid.aligned.2.1;omega
  · rw [addr,h.requestWord fit,eq]

theorem MemoryView.field (h : MemoryView d saved data n m)
    (i : Nat) (x : Address) (fit : i+8 ≤ 352) (align : i%8 = 0)
    (eq : readWord data (d.b.state.toNat+i) = x) :
    WordAt d m (Offset d.b.state i) x := by
  have scope := inside_offset d.valid.state (d := i) (w := 8) fit (by decide)
  have addr : (Offset d.b.state i).toNat = d.b.state.toNat + i :=
    offset_nat d.valid.state fit (by decide : 0 < 8)
  refine ⟨.inl scope,?_,Nat.le_trans scope.2 d.valid.state,?_⟩
  · rw [addr];have := d.valid.aligned.1;omega
  · rw [addr,h.stateWord fit,eq]

attribute [local irreducible] readWord

theorem MemoryView.first (h : MemoryView d saved d.m n m) :
    WordAt d m d.b.request d.q.first := by
  rw [show d.b.request = Offset d.b.request 0 by simp [Offset]]
  apply h.argField 0 _ (by decide) (by decide)
  have e := congrArg StreamLost.Request.first d.params
  dsimp only [requestAt,stateAt] at e
  exact e

theorem MemoryView.stop (h : MemoryView d saved d.m n m) :
    WordAt d m (Offset d.b.request 8) d.q.stop := by
  apply h.argField 8 _ (by decide) (by decide)
  have e := congrArg StreamLost.Request.stop d.params
  dsimp only [requestAt,stateAt] at e
  exact e

theorem MemoryView.fin (h : MemoryView d saved d.m n m) :
    WordAt d m (Offset d.b.request 16) d.q.fin := by
  apply h.argField 16 _ (by decide) (by decide)
  have e := congrArg StreamLost.Request.fin d.params
  dsimp only [requestAt,stateAt] at e
  exact e

theorem MemoryView.flagsAt (h : MemoryView d saved d.m n m) :
    WordAt d m (Offset d.b.state 48) d.s.flags := by
  apply h.field 48 _ (by decide) (by decide)
  have e := congrArg StreamLost.State.flags d.state
  dsimp only [requestAt,stateAt] at e
  exact e

theorem MemoryView.acks (h : MemoryView d saved d.m n m) :
    WordAt d m (Offset d.b.state 200) d.s.acks := by
  apply h.field 200 _ (by decide) (by decide)
  have e := congrArg StreamLost.State.acks d.state
  dsimp only [requestAt,stateAt] at e
  exact e

theorem MemoryView.frontier (h : MemoryView d saved d.marked n m) :
    WordAt d m (Offset d.b.state 112) d.s.acknowledged := by
  apply h.field 112 _ (by decide) (by decide)
  have same : readWord d.marked (d.b.state.toNat+112) = readWord d.m (d.b.state.toNat+112) :=
    by
      unfold readWord
      exact congrArg (BitVec.ofNat 64) (HistoryReserve.Registered.readAgree (m := d.marked) (m' := d.m)
        (i := d.b.state.toNat+112) (w := 8)
        (fun j _ => StreamLost.markOutside _ _ _ (by omega)))
  rw [same]
  have e := congrArg StreamLost.State.acknowledged d.state
  dsimp only [requestAt,stateAt] at e
  exact e

end Quic.StreamLoss.Registered

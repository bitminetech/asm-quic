import Proofs.QuicStreamOutDelivery
import Proofs.QuicStreamOutStage

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {q : State}
    {slots : List (Nat × Address)} {prior current : Word}

structure LiveWords (b : Buffers) (q : State) (word : Word) : Prop where
  flags : word (b.stream+48) = q.flags.toBitVec
  written : (word (b.stream+96)).toNat = b.q.queue.written
  sent : (word (b.stream+104)).toNat = q.sent
  tx : (word (b.stream+120)).toNat = b.q.txMax
  losses : LossImage b word q.losses
  limit : (word (b.connection+2112)).toNat = b.q.connMax
  charged : (word (b.connection+2120)).toNat = q.connSent

theorem DataView.live (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (old : Views prior orig) (now : Views current t)
    (inputs : Inputs b prior) : LiveWords b q current := by
  have state {v : Address} (hit : inside b.state v 8) :
      current v = wordAt m v :=
    (now v (subvalid g.state hit)).trans (sameWord g.state hit (fun _ => bank.state g))
  have stream {i : Nat} (fit : i+8 ≤ 352) (safe : 56 ≤ i ∧ i+8 ≤ 104 ∨ 112 ≤ i ∧ i+8 ≤ 128) :
      current (b.stream+BitVec.ofNat 64 i) = prior (b.stream+BitVec.ofNat 64 i) := by
    rw [state (g.streamRead fit),h.keep.stream g (.inr safe),old _ (subvalid g.state (g.streamRead fit))]
  have limit : current (b.connection+2112) = prior (b.connection+2112) :=
    (state (g.connectionRead (i := 2112) (by decide))).trans
      ((h.keep.conn g (d := 2112) (by decide) (by decide)).trans
        (old _ (subvalid g.state (g.connectionRead (i := 2112) (by decide)))).symm)
  refine ⟨(state g.flagRange.1).trans h.flags,
    (congrArg BitVec.toNat (stream (i := 96) (by decide) (by decide))).trans inputs.written,
    (congrArg BitVec.toNat (state (g.streamRead (i := 104) (by decide)))).trans h.sent,
    (congrArg BitVec.toNat (stream (i := 120) (by decide) (by decide))).trans inputs.tx,
    ?_,(congrArg BitVec.toNat limit).trans inputs.limit,
    (congrArg BitVec.toNat (state (g.connectionRead (i := 2120) (by decide)))).trans h.charged⟩
  constructor
  · have eq : current (b.stream+128) = wordAt m (b.stream+128) := state (g.streamRead (i := 128) (by decide))
    rw [eq]
    exact h.losses.count
  · intro i hi
    rw [state (g.rangeStart hi)]
    exact h.losses.first i hi
  · intro i hi
    rw [state (g.rangeStop hi)]
    exact h.losses.stop i hi

theorem Geometry.streamAligned (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 352) (mod : i%8 = 0) :
    (b.stream+BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have aligned := g.aligned b.stream (by simp)
  have loc : (b.stream+BitVec.ofNat 64 i).toNat = b.stream.toNat+i :=
    offset_nat g.slot fit (by decide)
  rw [loc,Nat.add_mod,aligned,mod]

theorem wordFromNat {w : Address} {n : Nat} (h : w.toNat = n) :
    w = BitVec.ofNat 64 n := by rw [← h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def retryFin (b : Buffers) : Transfer := ⟨b.q.queue.written,0,true⟩

end Quic.StreamOut.Registered

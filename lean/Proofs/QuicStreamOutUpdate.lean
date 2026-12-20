import Proofs.QuicStreamOutLiveWords

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {q : State}
    {v value : Address} {i : Nat}

/-- A state update leaves packet bytes, the committed prefix, and the
    unaligned leading bytes in place. -/
theorem DataView.update (h : DataView p b orig m q) (g : Geometry p b)
    {flags : UInt64} {sent charged : Nat} {losses : Losses}
    (preserved : ∀ x : Address, (∀ r ∈ b.changed, ¬ r.Contains x) → t x.toNat = m x.toNat)
    (flagWord : wordAt t (b.stream+48) = flags.toBitVec)
    (streamCount : (wordAt t (b.stream+104)).toNat = sent)
    (connCount : (wordAt t (b.connection+2120)).toNat = charged)
    (ranges : LossImage b (wordAt t) losses) :
    DataView p b orig t {q with flags, sent, connSent := charged, losses} := by
  have outside (x : Address) (away : ¬ b.state.Contains x) : t x.toNat = m x.toNat :=
    preserved x (fun _ mem hit => away (submem (g.changedInside mem) hit))
  have pkt (x : Address) (hit : b.record.Contains x) := outside x (g.recordState x hit)
  refine ⟨⟨h.within.room,h.within.slots⟩,?_,h.base,flagWord,streamCount,connCount,ranges,
    (sameWord g.record g.packetFlagsRange pkt).trans h.packetFlags,
    (sameWord g.record g.usedRange pkt).trans h.used,?_,?_,?_⟩
  · intro x clean
    exact (preserved x clean.1).trans (h.keep x clean)
  · intro j hj
    exact (congrArg UInt8.toBitVec (pkt _ (g.recordHit hj))).trans (h.packet j hj)
  · intro j hj
    exact (outside _ (fun hit => g.stateWire _ hit
      (g.atByteHit (Nat.lt_of_lt_of_le hj h.within.room)))).trans (h.wire j hj)
  · intro j hj
    exact (outside _ (fun hit => g.stateWire _ hit (g.leading hj))).trans (h.leading j hj)

theorem Geometry.streamWordNat (g : Geometry p b) (fit : i+8 ≤ 352) :
    (b.stream+BitVec.ofNat 64 i).toNat = b.stream.toNat+i :=
  offset_nat g.slot fit (by decide)

theorem Geometry.chargeNat (g : Geometry p b) :
    (b.connection+2120).toNat = b.connection.toNat+2120 :=
  offset_nat (subvalid g.state g.connRange) (d := 2120) (w := 8)
    (by change 2120+8 ≤ 2240;decide) (by decide)

theorem Geometry.chargeBelow (g : Geometry p b) :
    (b.connection+2120).toNat + 8 ≤ b.stream.toNat := by
  have := g.position
  have := g.conn
  rw [g.chargeNat,g.connection_nat,g.streamNat]
  omega

theorem preserveLosses (h : DataView p b orig m q) (g : Geometry p b)
    (before : v.toNat+8 ≤ b.stream.toNat+128) :
    LossImage b (wordAt (Quic.StreamFree.Registered.written m v value)) q.losses := by
  have fixed {j : Nat} (low : 128 ≤ j) (high : j+8 ≤ 352) :
      wordAt (Quic.StreamFree.Registered.written m v value) (b.stream+BitVec.ofNat 64 j) =
      wordAt m (b.stream+BitVec.ofNat 64 j) :=
    wordPreserved _ _ _ _ (.inl (by rw [g.streamWordNat high];omega))
  constructor
  · have eq : wordAt (Quic.StreamFree.Registered.written m v value) (b.stream+128) =
        wordAt m (b.stream+128) := fixed (j := 128) (by decide) (by decide)
    rw [eq];exact h.losses.count
  · intro j hj
    exact (congrArg BitVec.toNat (fixed (j := 136+16*j) (by omega) (by omega))).trans
      (h.losses.first j hj)
  · intro j hj
    have last := h.losses.stop j hj
    rw [rangeEnd] at last ⊢
    exact (congrArg BitVec.toNat (fixed (j := 136+16*j+8) (by omega) (by omega))).trans last

def flagStore (b : Buffers) (flags : UInt64) (m : Bytes) :=
  Quic.StreamFree.Registered.written m (b.stream+48) flags.toBitVec

theorem DataView.setFlags (h : DataView p b orig m q) (g : Geometry p b) (flags : UInt64) :
    DataView p b orig (flagStore b flags m) {q with flags} := by
  have pos : (b.stream+48).toNat = b.stream.toNat+48 := g.streamWordNat (i := 48) (by decide)
  have later : (b.stream+104).toNat = b.stream.toNat+104 := g.streamWordNat (i := 104) (by decide)
  have := g.chargeBelow
  unfold flagStore
  refine h.update g ?_ (wordWritten _ _ _)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inl (by omega)))).trans h.sent)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inr (by omega)))).trans h.charged)
    (preserveLosses h g (by omega))
  intro x clean
  exact if_neg (clean _ List.mem_cons_self)

end Quic.StreamOut.Registered

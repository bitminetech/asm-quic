import Proofs.QuicFramesOutApplicationError

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.StreamFrame.Registered (Placed ByteWrite)

def extend (s : State) (xs : List UInt8) :=
  {s with app := {s.app with wire := s.app.wire ++ xs}}

theorem DataView.append (h : DataView p b orig m q) (g : Geometry p b)
    {xs : List UInt8} (fit : b.start + q.app.wire.length + xs.length ≤ 1184)
    (put : Placed m t (b.atByte q.app.wire.length) xs) :
    DataView p b orig t (extend q xs) := by
  have same := g.outsideWire fit put
  have pkt (v : Address) (hit : b.record.Contains v) := same v (g.recordWire v hit)
  have state {v : Address} (hit : inside b.state v 8) : wordAt t v = wordAt m v :=
    sameWord g.state hit (fun v live => same v (g.stateWire v live))
  have sp : inside b.state b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  refine ⟨⟨?_,h.within.count,h.within.sent,h.within.credit,h.within.monotone,h.within.available⟩,
    fun v clean => (same v clean.2.2.1).trans (h.keep v clean),
    (state sp).trans h.spaceFlags,(state (g.spaceRead (i := 40) (by decide))).trans h.ackCount,
    (state (g.spaceRead (i := 48) (by decide))).trans h.ackAt,
    (state (g.spaceRead (i := 384) (by decide))).trans h.cryptoSent,
    (state (g.connectionRead (i := 72) (by decide))).trans h.flags,
    (state (g.connectionRead (i := 224) (by decide))).trans h.retirement,
    (congrArg BitVec.toNat (state (g.connectionRead (i := 2120) (by decide)))).trans h.charged,
    ?_,?_,(sameWord g.record (g.packetRead (d := 40) (by decide)) pkt).trans h.packetFlags,
    (sameWord g.record (g.packetRead (d := 48) (by decide)) pkt).trans h.used,?_,?_,?_⟩
  · change b.start + (q.app.wire ++ xs).length ≤ 1184
    rw [List.length_append,← Nat.add_assoc]
    exact fit
  · intro i delta eq
    obtain ⟨⟨x,hx,rfl⟩,image⟩ := h.changed i delta eq
    exact ⟨⟨x,hx,rfl⟩,SlotWords.updated (fun _ fit => state (g.streamRead hx fit)) image⟩
  · intro i hi
    exact (congrArg UInt8.toBitVec (pkt _ (regionByte g.record hi))).trans (h.packet i hi)
  · intro i hi
    simp only [extend,List.length_append] at hi ⊢
    by_cases before : i < q.app.wire.length
    · rw [List.getElem_append_left before]
      rw [put.kept _ (.inl (by rw [g.atByteNat (by omega),g.atByteNat (by omega)];omega))]
      exact h.wire _ before
    · rw [List.getElem_append_right (by omega)]
      have eq := put.data (i-q.app.wire.length) (by omega)
      rw [atByte_add,Nat.add_sub_of_le (by omega)] at eq
      exact eq
  · intro i hi
    have loc : (address b.output i).toNat = b.output.toNat + i :=
      offset_nat g.wire (d := i) (w := 1) (by change _ ≤ 1184;omega) (by decide)
    exact (put.kept _ (.inl (by rw [loc,g.atByteNat (by omega)];omega))).trans (h.leading i hi)
  · intro none x hx d fit
    exact (state (g.streamRead hx fit)).trans (h.unvisited none x hx d fit)

theorem Installed.extendView (bank : Installed p b m t slots) (g : Geometry p b)
    (h : DataView p b orig m q) {xs : List UInt8}
    (fit : b.start + q.app.wire.length + xs.length ≤ 1184)
    (put : Placed t u (b.atByte q.app.wire.length) xs) :
    ∃ m', Installed p b m' u slots ∧ DataView p b orig m' (extend q xs) := by
  obtain ⟨m',written,updated⟩ := bank.placed g fit put
  exact ⟨m',updated,h.append g fit written⟩

end Quic.FramesOut.Registered

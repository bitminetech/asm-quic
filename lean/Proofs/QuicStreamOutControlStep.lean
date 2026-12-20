import Proofs.QuicStreamOutControlView

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.StreamFrame.Registered (Placed)

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {s : State} {c : Control}

theorem ControlView.clear (h : ControlView b orig m s) (g : Geometry p b) (c : Control) :
    ControlView b orig (clearFlags b c s.flags m) (s.clear c.bit) := by
  have same (v : Address) (miss : ¬ (Region.mk (b.stream+48) 8).Contains v) :
      clearFlags b c s.flags m v.toNat = m v.toNat := by
    exact if_neg miss
  have pkt (v : Address) (hit : b.record.Contains v) :=
    same v (fun live => g.recordState v hit (submem g.flagRange.1 live))
  refine ⟨h.room,?_,h.fields,h.generation,h.base,clearedFlags _ _ _ _,
    (sameWord g.record g.packetFlagsRange pkt).trans h.packetFlags,
    (sameWord g.record g.usedRange pkt).trans h.used,?_,?_,?_⟩
  · intro v miss r w
    exact (same v miss).trans (h.keep v miss r w)
  · intro i hi
    exact (congrArg UInt8.toBitVec (pkt _ (g.recordHit hi))).trans (h.packet i hi)
  · intro i hi
    exact (same _ (fun live => g.stateWire _ (submem g.flagRange.1 live)
      (g.atByteHit (Nat.lt_of_lt_of_le hi h.room)))).trans (h.wire i hi)
  · intro i hi
    exact (same _ (fun live => g.stateWire _ (submem g.flagRange.1 live)
      (g.leading hi))).trans (h.leading i hi)

def encodedState (b : Buffers) (s : State) (c : Control) :=
  {s with wire := s.wire ++ c.encode b.q}

theorem ControlView.encode (h : ControlView b orig m s) (g : Geometry p b)
    (fit : s.wire.length + c.reserve ≤ b.q.room)
    (put : Placed m t (b.atByte s.wire.length) (c.encode b.q)) :
    ControlView b orig t (encodedState b s c) := by
  have width : s.wire.length + (c.encode b.q).length ≤ b.q.room :=
    Nat.le_trans (Nat.add_le_add_left (Control.fits b.q c) _) fit
  have same := g.outsideWire width put
  have pkt (v : Address) (hit : b.record.Contains v) := same v (g.recordWire v hit)
  refine ⟨by simpa only [encodedState,List.length_append] using width,?_,h.fields,h.generation,h.base,
    (sameWord g.state g.flagRange.1 (fun v hit => same v (g.stateWire v hit))).trans h.flags,
    (sameWord g.record g.packetFlagsRange pkt).trans h.packetFlags,
    (sameWord g.record g.usedRange pkt).trans h.used,?_,?_,?_⟩
  · intro v miss r w
    exact (same v w).trans (h.keep v miss r w)
  · intro i hi
    exact (congrArg UInt8.toBitVec (pkt _ (g.recordHit hi))).trans (h.packet i hi)
  · intro i hi
    simp only [encodedState,List.length_append] at hi ⊢
    by_cases before : i < s.wire.length
    · rw [List.getElem_append_left before]
      by_cases full : s.wire.length = b.q.room
      · have pos : 0 < (c.encode b.q).length := by
          cases c <;> simp [Control.encode]
        omega
      rw [put.kept _ (.inl (by rw [g.atByteNat (by omega),g.atByteNat (by omega)];omega))]
      exact h.wire _ before
    · rw [List.getElem_append_right (by omega)]
      have eq := put.data (i-s.wire.length) (by omega)
      rw [atByte_add,Nat.add_sub_of_le (by omega)] at eq
      exact eq
  · intro i hi
    have pos : s.wire.length < b.q.room := by
      have : 0 < c.reserve := by cases c <;> decide
      omega
    have loc : (StreamRead.address b.output i).toNat = b.output.toNat + i :=
      Quic.HeapAlloc.Registered.offset_nat g.wire (d := i) (w := 1)
        (by change _ ≤ b.q.skip+b.q.room;omega) (by decide)
    exact (put.kept _ (.inl (by rw [loc,g.atByteNat pos];omega))).trans (h.leading i hi)

def publishedState (b : Buffers) (s : State) (c : Control) :=
  {s with gate := nextGate s.gate, packet := controlPacket b.q s c}

theorem ControlView.publish (h : ControlView b orig m s) (g : Geometry p b)
    (done : Published b s c m t) :
    ControlView b orig t (publishedState b s c) := by
  refine ⟨h.room,?_,h.fields,h.generation,h.base,?_,done.flags,done.count,done.packet,?_,?_⟩
  · intro v miss r w
    exact (done.frame v r).trans (h.keep v miss r w)
  · exact (sameWord g.state g.flagRange.1 (fun v hit =>
      done.frame v (fun live => g.recordState v live hit))).trans h.flags
  · intro i hi
    exact (done.frame _ (fun live => g.recordWire _ live
      (g.atByteHit (Nat.lt_of_lt_of_le hi h.room)))).trans (h.wire i hi)
  · intro i hi
    exact (done.frame _ (fun live => g.recordWire _ live (g.leading hi))).trans (h.leading i hi)

end Quic.StreamOut.Registered

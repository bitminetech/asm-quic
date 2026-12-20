import Proofs.QuicFramesOutDataView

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

theorem DataView.delivery (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (result : u = reported b t q.app.wire.length) :
    Delivery b (byteView orig) q 0 (wordAt u) (byteView u) ∧ DataKeep p b orig u := by
  subst u
  have state {v : Address} (hit : inside b.state v 8) :
      wordAt (reported b t q.app.wire.length) v = wordAt m v := by
    apply sameWord g.state hit
    intro a live
    refine (outsideReport ?_).trans (bank.state g live)
    exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ live
  have packet {i : Nat} (lt : i < 160) :
      byteView (reported b t q.app.wire.length) (address b.packet i) = byteView m (address b.packet i) := by
    have live : b.record.Contains (address b.packet i) := regionByte g.record lt
    apply congrArg UInt8.toBitVec
    exact (outsideReport ((List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _
      (by simp) _ live)).trans (bank.outside _ (fun hit =>
        g.recordStack _ live (submem (Geometry.scratchStack _ _) hit)))
  have wire {v : Address} (live : b.wire.Contains v) :
      reported b t q.app.wire.length v.toNat = m v.toNat := by
    exact (outsideReport ((List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp g.apart).2).2).1 _ (by simp) _ live)).trans
      (bank.outside _ (fun hit => g.wireStack _ live (submem (Geometry.scratchStack _ _) hit)))
  have sp : inside b.state b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  refine ⟨⟨rfl,(state sp).trans h.spaceFlags,
    (state (g.spaceRead (i := 40) (by decide))).trans h.ackCount,
    (state (g.spaceRead (i := 48) (by decide))).trans h.ackAt,
    (state (g.spaceRead (i := 384) (by decide))).trans h.cryptoSent,
    (state (g.connectionRead (i := 72) (by decide))).trans h.flags,
    (state (g.connectionRead (i := 224) (by decide))).trans h.retirement,
    (congrArg BitVec.toNat (state (g.connectionRead (i := 2120) (by decide)))).trans h.charged,
    ?_,?_,?_,?_,?_⟩,?_⟩
  · intro i delta eq
    obtain ⟨⟨x,hx,rfl⟩,image⟩ := h.changed i delta eq
    apply SlotWords.updated _ image
    intro d fit
    exact state (g.streamRead hx fit)
  · intro i hi
    exact (packet hi).trans (h.packet i hi)
  · have := h.room
    rw [reportWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · apply List.ext_getElem
    · simp [snapshot]
    · intro i _ hi
      have value : reported b t q.app.wire.length (address b.cursor i).toNat = q.app.wire[i] :=
        (wire (g.atByteHit (n := i) (by have := h.room;omega))).trans (h.wire i hi)
      simp [snapshot,byteView,AppFrames.Registered.byteView,value]
  · intro i hi
    have hit : b.wire.Contains (address b.output i) :=
      regionByte g.wire (by change i < 1184;have := g.start;omega)
    exact congrArg UInt8.toBitVec ((wire hit).trans (h.leading i hi))
  · intro v clean
    exact (outsideReport clean.2.2.2.1).trans
      ((bank.outside v clean.2.2.2.2).trans (h.keep v clean))

end Quic.FramesOut.Registered

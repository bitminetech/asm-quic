import Proofs.QuicFramesOutFields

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

open Quic.StreamFree.Registered (written wordWritten)

inductive Update where
  | keys | count | deadline | crypto | flags
  deriving DecidableEq

def Update.field : Update → Field
  | .keys => .keys
  | .count => .count
  | .deadline => .deadline
  | .crypto => .crypto
  | .flags => .flags

def Update.set (q : State) (v : UInt64) : Update → State
  | .keys => {q with app := {q.app with gate := {q.app.gate with spaceFlags := v}}}
  | .count => {q with ackCount := v}
  | .deadline => {q with ackAt := v}
  | .crypto => {q with sent := v}
  | .flags => {q with app := {q.app with flags := v}}

theorem Update.within (h : DataView p b orig m q) (x : Update) (v : UInt64)
    (valid : x = .crypto → b.cryptoSent.toNat ≤ v.toNat ∧ v.toNat ≤ b.cryptoSize) :
    Within (readRequest b orig) b.sent b.cryptoSent.toNat (x.set q v) := by
  cases x <;> refine ⟨h.room,h.within.count,h.within.sent,h.within.credit,?_,?_⟩
  all_goals first | exact h.within.monotone | exact h.within.available | skip
  · exact (valid rfl).1
  · simpa [Update.set,readRequest,request,snapshot] using (valid rfl).2

theorem DataView.store (h : DataView p b orig m q) (g : Geometry p b) (x : Update) (w : UInt64)
    (valid : x = .crypto → b.cryptoSent.toNat ≤ w.toNat ∧ w.toNat ≤ b.cryptoSize) :
    DataView p b orig (written m (x.field.loc b) w.toBitVec) (x.set q w) := by
  have outside (a : Address) (miss : ¬ b.state.Contains a) :=
    Field.outside (b := b) m x.field w.toBitVec a (fun hit => miss (submem (x.field.valid g) hit))
  have packet (a : Address) (hit : b.record.Contains a) :=
    outside a (fun live => (List.pairwise_cons.mp g.apart).1 _ (by simp) a live hit)
  have wire (a : Address) (hit : b.wire.Contains a) :=
    outside a (fun live => g.stateWire a live hit)
  have keep := Field.preserved g m x.field w.toBitVec
  refine ⟨Update.within h x w valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a clean
    exact (x.field.outside m w.toBitVec a (clean.1 _ (x.field.changed b))).trans (h.keep _ clean)
  · cases x
    · exact wordWritten _ _ _
    · exact (keep .keys (by decide)).trans h.spaceFlags
    · exact (keep .keys (by decide)).trans h.spaceFlags
    · exact (keep .keys (by decide)).trans h.spaceFlags
    · exact (keep .keys (by decide)).trans h.spaceFlags
  · cases x
    · exact (keep .count (by decide)).trans h.ackCount
    · exact wordWritten _ _ _
    · exact (keep .count (by decide)).trans h.ackCount
    · exact (keep .count (by decide)).trans h.ackCount
    · exact (keep .count (by decide)).trans h.ackCount
  · cases x
    · exact (keep .deadline (by decide)).trans h.ackAt
    · exact (keep .deadline (by decide)).trans h.ackAt
    · exact wordWritten _ _ _
    · exact (keep .deadline (by decide)).trans h.ackAt
    · exact (keep .deadline (by decide)).trans h.ackAt
  · cases x
    · exact (keep .crypto (by decide)).trans h.cryptoSent
    · exact (keep .crypto (by decide)).trans h.cryptoSent
    · exact (keep .crypto (by decide)).trans h.cryptoSent
    · exact wordWritten _ _ _
    · exact (keep .crypto (by decide)).trans h.cryptoSent
  · cases x
    · exact (keep .flags (by decide)).trans h.flags
    · exact (keep .flags (by decide)).trans h.flags
    · exact (keep .flags (by decide)).trans h.flags
    · exact (keep .flags (by decide)).trans h.flags
    · exact wordWritten _ _ _
  · cases x
    · exact (keep .retire (by decide)).trans h.retirement
    · exact (keep .retire (by decide)).trans h.retirement
    · exact (keep .retire (by decide)).trans h.retirement
    · exact (keep .retire (by decide)).trans h.retirement
    · exact (keep .retire (by decide)).trans h.retirement
  · cases x
    · exact (congrArg BitVec.toNat (keep .charged (by decide))).trans h.charged
    · exact (congrArg BitVec.toNat (keep .charged (by decide))).trans h.charged
    · exact (congrArg BitVec.toNat (keep .charged (by decide))).trans h.charged
    · exact (congrArg BitVec.toNat (keep .charged (by decide))).trans h.charged
    · exact (congrArg BitVec.toNat (keep .charged (by decide))).trans h.charged
  · intro i delta eq
    have hit : q.app.changed i = some delta := by cases x <;> exact eq
    obtain ⟨⟨y,hy,rfl⟩,image⟩ := h.changed i delta hit
    exact ⟨⟨y,hy,rfl⟩,(x.field.stream g m w.toBitVec hy).updated image⟩
  · intro i hi
    have same := (congrArg UInt8.toBitVec (packet _ (regionByte g.record hi))).trans (h.packet i hi)
    cases x <;> exact same
  · have same := (sameWord g.record (g.packetRead (d := 40) (by decide)) packet).trans h.packetFlags
    cases x <;> exact same
  · have same := (sameWord g.record (g.packetRead (d := 48) (by decide)) packet).trans h.used
    cases x <;> exact same
  · have same : WireView b (written m (x.field.loc b) w.toBitVec) q.app.wire :=
      fun i hi => (wire _ (g.atByteHit (by have := h.room;omega))).trans (h.wire i hi)
    cases x <;> exact same
  · intro i hi
    have hit : b.wire.Contains (address b.output i) :=
      regionByte g.wire (by change i < 1184;have := g.start;omega)
    exact (wire _ hit).trans (h.leading i hi)
  · intro none slot hx d fit
    have unseen : ∀ i, q.app.changed i = Option.none := by cases x <;> exact none
    exact (x.field.stream g m w.toBitVec hx d fit).trans (h.unvisited unseen slot hx d fit)

end Quic.FramesOut.Registered

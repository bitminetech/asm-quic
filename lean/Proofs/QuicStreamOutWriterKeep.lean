import Proofs.QuicStreamOutWriterTrace

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFrame.Registered (Effect address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q : State} {job : Transfer} {orig m t u : Bytes} {r : StreamFrame.Result}
    {slots : List (Nat × Address)} {i : Nat}

theorem Geometry.writerPrior (g : Geometry p b) (room : q.wire.length ≤ b.q.room)
    (h : Effect p (writer b calls layout q job) t u r) (hi : i < b.q.skip+q.wire.length) :
    u (address b.output i).toNat = t (address b.output i).toNat := by
  let w := writer b calls layout q job
  let v := address b.output i
  let n := b.q.skip + q.wire.length
  let d := n - n%8
  have hi' : i < n := hi
  have fit : i < b.wire.size := by change i < b.q.skip+b.q.room;omega
  have hit : b.wire.Contains v := offset_in g.wire (includes (Nat.le_refl b.wire.size)) fit
  by_cases live : w.wire.Contains v
  · have pos : 0 < w.wire.size := by unfold Region.Contains at live;omega
    have size : d+w.wire.size ≤ b.wire.size := by
      change n-n%8 + (n%8 + (b.q.room-q.wire.length)) ≤ b.q.skip+b.q.room
      unfold n;omega
    have base : w.wire.base.toNat = b.output.toNat+d := offset_nat g.wire size pos
    have addr : v.toNat = b.output.toNat+i := offset_nat g.wire (w := 1) fit (by decide)
    have low : d ≤ i := by have := live.1;omega
    have small : i-d < n%8 := by unfold d;omega
    have part : i-d < w.wire.size := by
      change i-d < n%8 + (b.q.room-q.wire.length)
      omega
    have before := h.delivered.preserved (i-d) part (.inl small)
    have eq : address w.output (i-d) = v := by
      change address (address b.output d) _ = _
      rw [address_add,Nat.add_sub_of_le low]
    change StreamFrame.Registered.byteView u (address w.output (i-d)) =
      StreamFrame.Registered.byteView t (address w.output (i-d)) at before
    rw [eq] at before
    exact congrArg UInt8.ofBitVec before
  · exact h.outside v ⟨fun x => g.recordWire _ x hit,live,
      fun x => g.wireStack _ hit (submem (g.localInside (off := 64) (n := 16)
        (by decide) (by decide)) x),
      fun x => g.wireStack _ hit (submem (Geometry.scratchStack _ _)
        (submem (g.writerScratch (calls := calls) (layout := layout) (s := q) (job := job)) x))⟩

theorem Geometry.writerOutside (g : Geometry p b) (room : q.wire.length ≤ b.q.room)
    (h : Effect p (writer b calls layout q job) t u r) {v : Address}
    (packet : ¬ b.record.Contains v) (wire : ¬ b.wire.Contains v)
    (stack : ¬ (b.scratch p).Contains v) : u v.toNat = t v.toNat :=
  h.outside v ⟨packet,fun x => wire ((g.writerWire (calls := calls) (layout := layout)
    (job := job) room).2 _ x),fun x => stack (submem g.writerCounts x),
    fun x => stack (submem (g.writerScratch (calls := calls) (layout := layout) (s := q) (job := job)) x)⟩

theorem Installed.afterWriter (bank : Installed p b m t slots) (g : Geometry p b)
    (room : q.wire.length ≤ b.q.room)
    (h : Effect p (writer b calls layout q job) t u r) {d : Nat} {w : Address}
    (saved : (d,w) ∈ slots) (safe : d+8 ≤ bodyStart p+64 ∨ bodyStart p+80 ≤ d) :
    wordAt u (cell p b d) = w := by
  obtain ⟨hit,pos,_⟩ := bank.aligned _ _ saved
  refine Eq.trans ?_ (bank.value _ _ saved)
  apply sameWord (subvalid g.scratch hit) (includes (Nat.le_refl 8))
  intro v live
  have st := submem (Geometry.scratchStack p b) (submem hit live)
  refine h.outside v ⟨fun x => g.recordStack _ x st,fun x => g.wireStack _
    ((g.writerWire (calls := calls) (layout := layout) (job := job) room).2 _ x) st,?_,?_⟩
  · intro x
    change (Region.mk (localPtr p b 64) 16).Contains v at x
    have loc := g.localFit (off := 64) (by decide)
    simp only [Region.Contains] at live x
    omega
  · intro x
    have endAt := (g.writerStack (calls := calls) (layout := layout) (s := q) (job := job)).2
    have high := submem (StreamFrame.Registered.Geometry.scratchStack p
      (writer b calls layout q job)) x
    simp only [Region.Contains,StreamFrame.Registered.Buffers.stack] at live high endAt
    omega

end Quic.StreamOut.Registered

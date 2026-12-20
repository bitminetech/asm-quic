import Proofs.QuicAppFramesWriterKeep

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

open Quic.StreamFrame.Registered (address_add)

theorem Geometry.writerChanged (g : Geometry p b) (hx : StreamSlot job ∈ b.slots)
    {r : Region} (mem : r ∈ (writer b calls layout s job).changed)
    (v : Address) (live : r.Contains v) :
    (b.slot job.source.slot).Contains v ∨
      (Region.mk b.connection 2520).Contains v := by
  change r ∈ b.fields job.source.slot ++ [⟨b.connection+2120,8⟩] at mem
  simp only [Buffers.fields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl)|rfl
  · exact .inl (submem (inside_offset (g.slot hx) (d := 48) (w := 8) (by change 48+8 ≤ 352;decide) (by decide)) live)
  · exact .inl (submem (inside_offset (g.slot hx) (d := 104) (w := 8) (by change 104+8 ≤ 352;decide) (by decide)) live)
  · exact .inl (submem (inside_offset (g.slot hx) (d := 128) (w := 1) (by change 128+1 ≤ 352;decide) (by decide)) live)
  · exact .inl (submem (inside_offset (g.slot hx) (d := 136) (w := 64) (by change 136+64 ≤ 352;decide) (by decide)) live)
  · exact .inr (submem (inside_offset (subvalid g.state g.connRange)
      (d := 2120) (w := 8) (by change 2120+8 ≤ 2520;decide) (by decide)) live)

theorem WriterResult.other (h : WriterResult p b calls layout s job t u)
    (g : Geometry p b) (child : StreamOut.Registered.Geometry p (writer b calls layout s job))
    (hx : StreamSlot job ∈ b.slots) (bank : Installed p b m t slots)
    (hy : x ∈ b.slots) (ne : x.index ≠ job.source.slot) :
    SlotWords (b.stream x.index) (wordAt m) (wordAt u) := by
  intro d fit
  have hit := g.streamRead hy fit
  refine Eq.trans (h.keep.read child hit ?_) (sameWord g.state hit (fun _ => bank.state g))
  intro r mem v live other
  have pos : (b.slot x.index).Contains v := submem (inside_offset (g.slot hy) fit (by decide)) live
  rcases g.writerChanged (calls := calls) (layout := layout) (s := s) hx mem v other with a|a
  · exact g.otherSlot hy hx ne v pos a
  · have := g.conn
    simp only [Region.Contains,Buffers.slot,g.streamNat hy,Buffers.streamOffset,g.connection_nat] at pos a
    omega

theorem WriterResult.table (h : WriterResult p b calls layout s job t u)
    (g : Geometry p b) (child : StreamOut.Registered.Geometry p (writer b calls layout s job))
    (hx : StreamSlot job ∈ b.slots) (bank : Installed p b m t slots) :
    wordAt u (tablePtr b) = wordAt m (tablePtr b) := by
  have hit := indexTable g
  refine Eq.trans (h.keep.read (v := tablePtr b) child hit ?_) (sameWord g.state hit (fun _ => bank.state g))
  intro r mem v live other
  have := g.connStart
  have := g.conn
  have := g.tableEnd
  have addr : (tablePtr b).toNat = b.arena.toNat+928 :=
    offset_nat g.state (d := 928) (w := 8) (by change 928+8 ≤ b.q.arena;omega) (by decide)
  have pos : (b.stream job.source.slot).toNat = b.arena.toNat+b.streamOffset job.source.slot :=
    g.streamNat (x := StreamSlot job) hx
  simp only [Region.Contains,addr] at live
  rcases g.writerChanged (calls := calls) (layout := layout) (s := s) hx mem v other with a|a <;>
    simp only [Region.Contains,Buffers.slot,pos,Buffers.streamOffset,g.connection_nat] at a <;> omega

theorem WriterResult.wire (h : WriterResult p b calls layout s job t u)
    (g : Geometry p b) (hx : StreamSlot job ∈ b.slots) (bank : Installed p b m t slots)
    (room : s.wire.length ≤ b.q.room) (prior : WireView b m s.wire) :
    WireView b u (s.wire ++ (runStream b.q s job).wire) := by
  intro i hi
  by_cases before : i < s.wire.length
  · rw [List.getElem_append_left before,← prior _ before]
    refine Eq.trans ?_ (bank.wire g (g.atByteHit (Nat.lt_of_lt_of_le before room)))
    change u (address (address b.output b.q.skip) i).toNat =
      t (address (address b.output b.q.skip) i).toNat
    rw [address_add]
    exact g.writerPrior room hx h (by omega)
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have pos : i-s.wire.length < (runStream b.q s job).wire.length := by omega
    have appended := h.delivered.output
    rw [writerCursor] at appended
    have atIndex := congrArg (fun xs : List UInt8 => xs[i-s.wire.length]?) appended
    simp [StreamRead.snapshot,byteView,List.getElem?_eq_getElem,pos,atByte_add,
      Nat.add_sub_of_le (by omega : s.wire.length ≤ i)] at atIndex
    exact atIndex

end Quic.AppFrames.Registered

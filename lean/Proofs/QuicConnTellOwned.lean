import Proofs.QuicConnTellArenaVisit
import Proofs.QuicConnTellFocus

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec)
open Quic.StreamTell (Segment)
open Quic.StreamTell.Registered (read64At SegmentAt byteRun)

set_option maxHeartbeats 3000000

variable {l : Layout} {m t : Bytes} {n : Nat} {h : Heap m n} {k : Heap t n}
    {keep edit : Nat → Prop} {rs prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State}

def SlotFields (l : Layout) (m t : Bytes) (i : Nat) : Prop :=
  ∀ d w, d+w ≤ 352 → (d+w ≤ 24 ∨ 32 ≤ d) →
    readLE t (l.slot i+d) w = readLE m (l.slot i+d) w

theorem Transit.otherSlot {j : Nat}
    (e : Transit h k (VisitEdit (l.focus prior x.index (xs.map Stream.index))) keep rs)
    (bounds : StreamFree.Bounds l.base h.start) (valid : j < l.streams) (other : j ≠ x.index) :
    SlotFields l m t j := by
  have fit : fixedBytes ≤ l.slot j ∧ l.slot j+352 ≤ h.start ∧ l.slot j%8 = 0 :=
    bounds.slot_fit valid
  have middle : l.conn+2520 ≤ l.table := (connBounds bounds).2
  intro d w end' notLink
  refine e.field _ _ (.inr ⟨by omega,by omega⟩) ?_
  intro i lo hi hit
  simp only [VisitEdit,RetireEdit,StreamFree.Field,FlowEdit,SlotEdit,Layout.focus,
    StreamFree.Layout.root,StreamFree.Layout.next,StreamFree.Layout.stream,StreamFree.Layout.slot,
    StreamFree.Layout.table,StreamFree.Layout.conn] at hit
  unfold Layout.slot Layout.conn Layout.table at *
  simp only [StreamAt.slotOffset,StreamAt.stride] at *
  rcases hit with (field|flag|credit)|(slot|⟨a,rfl|⟨idx,_,rfl⟩,left,right⟩) <;> omega

theorem SlotFields.same (f : SlotFields l m t x.index) :
    readStream l t x.index x.queue = readStream l m x.index x.queue := by
  have gen : readLE t (l.slot x.index) 4 = readLE m (l.slot x.index) 4 :=
    f 0 4 (by decide) (by decide)
  unfold readStream
  simp only [read64At,gen,f 32 8 (by decide) (by decide),
    f 40 8 (by decide) (by decide),
    f 56 8 (by decide) (by decide),
    f 112 8 (by decide) (by decide),
    f 312 8 (by decide) (by decide),
    f 336 8 (by decide) (by decide),
    f 48 8 (by decide) (by decide),
    f 328 8 (by decide) (by decide),
    f 344 8 (by decide) (by decide)]

theorem Transit.link (e : Transit h k edit keep rs) {addr : Nat}
    (old : ∃ c, allocatedBlock h addr = some c) (saved : keep addr) :
    readLE t addr 8 = readLE m addr 8 := by
  obtain ⟨c,pick⟩ := old
  have minSize := block_min (h.headers _ (allocatedBlock_spec pick).1).1
  exact e.block _ _ saved pick addr 8 (Nat.le_refl _) (by unfold headerBytes;omega)

theorem Transit.segment (e : Transit h k edit keep rs) {y : Segment} {a : Block}
    (content : SegmentAt m y) (survives : keep y.block) (old : allocatedBlock h y.block = some a)
    (fits : headerBytes+24+y.data.length ≤ blockBytes a.order) : SegmentAt t y := by
  refine ⟨(e.block _ _ survives old (y.block+8) 8 (by omega) (by omega)).trans content.offset,
    (e.block _ _ survives old (y.block+16) 8 (by omega) (by omega)).trans content.size,?_⟩
  apply content.payload.keep
  intro i lo hi
  have eq := e.block _ _ survives old i 1 (by omega) (by omega)
  have atByte (f : Bytes) : readLE f i 1 = (f i).toNat := by
    rw [StreamDropRx.readLE_succ]
    simp [readLE,EthLib.Base.ByteOrder.ofLE]
  rw [atByte,atByte] at eq
  exact UInt8.toNat_inj.mp eq

theorem Owned.transfer (src : Owned l h tx x) (e : Transit h k edit keep rs)
    (same : SlotFields l m t x.index) (saved : ∀ addr ∈ blocks tx x, keep addr) :
    Owned l k tx x := by
  have send (addr) (mem : addr ∈ tx x.index) := saved addr (List.mem_append_left _ mem)
  have recv (addr) (mem : addr ∈ x.queue.map Segment.block) := saved addr (List.mem_append_right _ mem)
  refine ⟨(same.same (x := x)).trans src.fields,⟨src.send.distinct,?_,?_,?_⟩,
    ⟨src.receive.distinct,?_,?_,?_⟩,?_,?_⟩
  · exact (same 72 8 (by decide) (by decide)).trans src.send.head
  · intro i addr hit
    have mem := List.mem_of_getElem? hit
    exact (e.link (src.send.allocated _ mem) (send _ mem)).trans (src.send.links i _ hit)
  · intro addr mem
    obtain ⟨c,pick⟩ := src.send.allocated addr mem
    exact ⟨c,e.pick _ _ (send _ mem) pick⟩
  · exact (same 304 8 (by decide) (by decide)).trans src.receive.head
  · intro i addr hit
    have mem := List.mem_of_getElem? hit
    exact (e.link (src.receive.allocated _ mem) (recv _ mem)).trans (src.receive.links i _ hit)
  · intro addr mem
    obtain ⟨c,pick⟩ := src.receive.allocated addr mem
    exact ⟨c,e.pick _ _ (recv _ mem) pick⟩
  · intro y mem
    obtain ⟨c,pick,fit⟩ := src.owns y mem
    exact e.segment (src.contents _ mem) (recv _ (List.mem_map_of_mem mem)) pick fit
  · intro y mem
    obtain ⟨c,pick,fit⟩ := src.owns y mem
    exact ⟨c,e.pick _ _ (recv _ (List.mem_map_of_mem mem)) pick,fit⟩

end Quic.ConnTell.Registered

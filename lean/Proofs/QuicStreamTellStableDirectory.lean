import Proofs.QuicStreamTellStable

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

variable {keep : Nat → Prop}

theorem Stable.directory (e : Stable h k keep) (g : Geometry p b)
    (d : StreamFree.Directory b.layout (localBytes b m) h.start) :
    StreamFree.Directory b.layout (localBytes b t) k.start := by
  have low := g.fixed
  have mid := g.conn
  have high := g.slot.1
  have top := d.bounds.extent
  have table : b.layout.table ≤ h.start := by omega
  have headerWord (i : Nat) (fit : i+8 ≤ 960) :=
    e.field i 8 (.inl fit) (by unfold Editable;intros;omega)
  have live := e.field (b.layout.conn+4) 4 (.inr ⟨by unfold fixedBytes;omega,by omega⟩)
    (by unfold Editable;intros;omega)
  have root := e.field b.layout.root 8 (.inr ⟨d.bounds.root_fit.1,by have := d.bounds.root_fit;omega⟩)
    (by unfold Editable StreamFree.Layout.root;intros;omega)
  rw [e.start]
  refine ⟨d.bounds,⟨(headerWord 912 (by decide)).trans d.header.connTable,
    (headerWord 920 (by decide)).trans d.header.connCount,(headerWord 928 (by decide)).trans d.header.streamTable,
    (headerWord 936 (by decide)).trans d.header.streamCount,live.trans d.header.live⟩,
    d.unique,d.links.rebase (root.trans d.links.front_eq) ?_⟩
  intro j hit
  have fit := d.bounds.slot_fit (d.links.valid hit)
  have same (i w : Nat) (lo : b.layout.slot j ≤ i) (hi : i+w ≤ b.layout.slot j+32) :
      readLE (localBytes b t) i w = readLE (localBytes b m) i w := by
    apply e.field i w (.inr ⟨by omega,by omega⟩)
    unfold Editable StreamFree.Layout.stream StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride at *
    intros
    omega
  exact ⟨same _ _ (by omega) (by omega),same _ _ (by omega) (by omega),
    same _ _ (by unfold StreamFree.Layout.next;omega) (by unfold StreamFree.Layout.next;omega)⟩

theorem Stable.link (e : Stable h k keep) (old : ∃ c, allocatedBlock h off = some c)
    (survives : keep off) :
    readLE (localBytes b t) off 8 = readLE (localBytes b m) off 8 := by
  obtain ⟨c,found⟩ := old
  have minSize := HeapAlloc.block_min (h.headers _ (allocatedBlock_spec found).1).1
  exact e.block _ _ survives found off 8 (Nat.le_refl _) (by unfold headerBytes;omega)

theorem Stable.send (e : Stable h k keep) (g : Geometry p b)
    (slot : b.layout.stream+352 ≤ h.start)
    (old : StreamDrop.Chain h b.layout.stream tx) (survives : ∀ addr ∈ tx, keep addr) :
    StreamDrop.Chain k b.layout.stream tx := by
  have := g.slot
  have := g.conn
  have := g.fixed
  refine ⟨old.distinct,?_,?_,?_⟩
  · refine Eq.trans ?_ old.head
    apply e.field (b.layout.stream+72) 8 (.inr ⟨by unfold fixedBytes;omega,by omega⟩)
    unfold Editable
    intros
    omega
  · intro i addr hit
    have mem := List.mem_of_getElem? hit
    exact (e.link (old.allocated _ mem) (survives _ mem)).trans (old.links i addr hit)
  · intro addr hit
    obtain ⟨c,found⟩ := old.allocated addr hit
    exact ⟨c,e.pick _ _ (survives _ hit) found⟩

theorem Stable.segment (e : Stable h k keep) (content : SegmentAt (localBytes b m) x)
    (survives : keep x.block) (old : allocatedBlock h x.block = some a)
    (fits : headerBytes+24+x.data.length ≤ blockBytes a.order) :
    SegmentAt (localBytes b t) x := by
  refine ⟨(e.block _ _ survives old (x.block+8) 8 (by omega) (by omega)).trans content.offset,
    (e.block _ _ survives old (x.block+16) 8 (by omega) (by omega)).trans content.size,?_⟩
  apply content.payload.keep
  intro i lo hi
  have eq := e.block _ _ survives old i 1 (by omega) (by omega)
  have atByte (f : Bytes) : readLE f i 1 = (f i).toNat := by
    rw [StreamDropRx.readLE_succ]
    simp [readLE,EthLib.Base.ByteOrder.ofLE]
  rw [atByte,atByte] at eq
  exact UInt8.toNat_inj.mp eq

end Quic.StreamTell.Registered

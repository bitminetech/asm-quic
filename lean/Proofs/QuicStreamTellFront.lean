import Proofs.QuicStreamTellPublishedList
import Proofs.QuicStreamFreeDirectory
import Proofs.QuicStreamDropRxReference

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (written wordAt subvalid subinside submem)

set_option maxHeartbeats 1500000

def firstBlock (xs : List Segment) := StreamDropRx.first (xs.map Segment.block)
def blockPtr (b : Buffers) (x : Segment) := b.arena + BitVec.ofNat 64 x.block

structure BlockSpan (b : Buffers) (x : Segment) : Prop where
  afterSlot : b.layout.stream + 352 ≤ x.block
  fits : x.block + 24 + x.data.length ≤ b.extent
  aligned : x.block % 8 = 0

structure Front (b : Buffers) (m : Bytes) (s : State) : Prop where
  head : readLE (localBytes b m) (b.layout.stream + 304) 8 = firstBlock s.queue
  cursor : read64At (localBytes b m) (b.layout.stream + 312) = s.credit.stream.consumed
  span : ∀ x ∈ s.queue, BlockSpan b x
  segments : ∀ x ∈ s.queue, SegmentAt (localBytes b m) x

variable {b : Buffers} {p : Profile} {m t : Bytes} {xs : List Segment} {tx : List Nat}
    {x : Segment} {s : State} {q : Request} {d : Nat} {slots : List (Nat × Address)}

theorem Inputs.span (h : Inputs b m xs tx) (hx : x ∈ xs) : BlockSpan b x := by
  obtain ⟨a,hit,size⟩ := h.owns x hx
  obtain ⟨mem,_,pos⟩ := HeapFree.allocatedBlock_spec hit
  have align := (HeapFree.block_bounds h.heap mem).1
  have base := h.heap.startAligned
  have before : b.layout.stream + 352 ≤ h.heap.start :=
    (h.owner.directory.slot (heap := h.heap)).beforeHeap
  have bound := h.heap.containsHeap.2
  have fits := (h.heap.headers a mem).2.2.2.1
  unfold HeapFree.payloadOffset HeapAlloc.headerBytes at pos
  unfold HeapAlloc.headerBytes at size
  exact ⟨by omega,by omega,by omega⟩

theorem Inputs.front (h : Inputs b m xs tx) : Front b m (readState b m xs) :=
  ⟨h.owner.receive.head,rfl,fun _ hx => h.span hx,h.contents⟩

theorem BlockSpan.addr (a : BlockSpan b x) (g : Geometry p b) :
    (blockPtr b x).toNat = b.arena.toNat + x.block :=
  offset_nat g.state (w := 24) (Nat.le_trans (Nat.le_add_right ..) a.fits) (by decide)

theorem BlockSpan.valid (a : BlockSpan b x) (g : Geometry p b) :
    inside b.state (blockPtr b x) (24+x.data.length) :=
  inside_offset g.state (by rw [← Nat.add_assoc];exact a.fits) (by omega)

theorem BlockSpan.field (a : BlockSpan b x) (g : Geometry p b) (fit : d+8 ≤ 24) :
    inside b.state (blockPtr b x + BitVec.ofNat 64 d) 8 :=
  subinside (a.valid g) (inside_offset (subvalid g.state (a.valid g)) (by dsimp;omega) (by decide))

theorem BlockSpan.fieldNat (a : BlockSpan b x) (g : Geometry p b) (fit : d+8 ≤ 24) :
    (blockPtr b x + BitVec.ofNat 64 d).toNat = (blockPtr b x).toNat+d :=
  offset_nat (subvalid g.state (a.valid g)) (w := 8) (by dsimp;omega) (by decide)

theorem BlockSpan.fieldAlign (a : BlockSpan b x) (g : Geometry p b) (fit : d+8 ≤ 24) (al : d%8 = 0) :
    (blockPtr b x + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  rw [a.fieldNat g fit,a.addr g]
  have := g.aligned b.arena (by simp)
  have := a.aligned
  omega

theorem Installed.blockWord (bank : Installed p b m t slots) (g : Geometry p b)
    (a : BlockSpan b x) (fit : d+8 ≤ 24) :
    wordAt t (blockPtr b x + BitVec.ofNat 64 d) = read64At (localBytes b m) (x.block+d) := by
  rw [sameWord g.state (a.field g fit) (bank.state g)]
  simp only [wordAt,a.fieldNat g fit,a.addr g,read64At,HeapAlloc.readLE,localBytes,Nat.add_assoc]

theorem Front.headWord (src : Front b m s) (g : Geometry p b) (bank : Installed p b m t slots) :
    wordAt t (b.stream+304) = BitVec.ofNat 64 (firstBlock s.queue) := by
  exact (bank.streamField g (d := 304) (by decide)).trans (congrArg (BitVec.ofNat 64) src.head)

theorem Front.cursorWord (src : Front b m s) (g : Geometry p b) (bank : Installed p b m t slots) :
    wordAt t (b.stream+312) = s.credit.stream.consumed :=
  (bank.streamField g (d := 312) (by decide)).trans src.cursor

theorem Front.offsetWord (src : Front b m s) (g : Geometry p b) (bank : Installed p b m t slots)
    (hx : x ∈ s.queue) : wordAt t (blockPtr b x+8) = BitVec.ofNat 64 x.offset :=
  (bank.blockWord g (src.span x hx) (d := 8) (by decide)).trans
    (congrArg (BitVec.ofNat 64) (src.segments x hx).offset)

theorem Front.sizeWord (src : Front b m s) (g : Geometry p b) (bank : Installed p b m t slots)
    (hx : x ∈ s.queue) : wordAt t (blockPtr b x+16) = BitVec.ofNat 64 x.data.length :=
  (bank.blockWord g (src.span x hx) (d := 16) (by decide)).trans
    (congrArg (BitVec.ofNat 64) (src.segments x hx).size)

end Quic.StreamTell.Registered

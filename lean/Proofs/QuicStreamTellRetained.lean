import Proofs.QuicStreamTellTrim
import Proofs.QuicStreamFreeCell

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid written wordWritten_nat)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamDropRx (readLE_agree)

set_option maxHeartbeats 3000000

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Segment} {n i : Nat}

theorem BlockSpan.payloadPosition (span : BlockSpan b x) (g : Geometry p b)
    (lt : n < x.data.length) :
    (Registered.compact b x n).dst.toNat = b.arena.toNat+(x.block+24) ∧
    (Registered.compact b x n).src.toNat = b.arena.toNat+(x.block+24)+n := by
  have ok := subvalid g.state (span.valid g)
  have dst := inside_offset ok (d := 24) (w := x.data.length) (by dsimp;omega) (by omega)
  have a : (blockPtr b x+24).toNat = (blockPtr b x).toNat+24 :=
    offset_nat ok (d := 24) (w := 1) (by dsimp;omega) (by decide)
  rw [span.addr g,Nat.add_assoc] at a
  exact ⟨a,(offset_nat (subvalid ok dst) (w := 1) lt (by decide)).trans
    (congrArg (fun v => v+n) a)⟩

theorem BlockSpan.addresses (span : BlockSpan b x) (g : Geometry p b) :
    (blockPtr b x+8).toNat = b.arena.toNat+(x.block+8) ∧
    (blockPtr b x+16).toNat = b.arena.toNat+(x.block+16) := by
  constructor
  · exact (span.fieldNat g (d := 8) (by decide)).trans (by rw [span.addr g,Nat.add_assoc])
  · exact (span.fieldNat g (d := 16) (by decide)).trans (by rw [span.addr g,Nat.add_assoc])

theorem BlockSpan.trimOutside (span : BlockSpan b x) (g : Geometry p b)
    (away : i < b.arena.toNat+(x.block+8) ∨ b.arena.toNat+(x.block+24) ≤ i) :
    trimmed b m x n i = m i := by
  obtain ⟨a,c⟩ := span.addresses g
  unfold trimmed shortened written HeapAlloc.Write.apply
  rw [if_neg (by simp only [a];omega),if_neg (by simp only [c];omega)]

theorem BlockSpan.retainOutside (span : BlockSpan b x) (g : Geometry p b)
    (lt : n < x.data.length)
    (away : i < b.arena.toNat+(x.block+8) ∨ b.arena.toNat+(x.block+24)+(x.data.length-n) ≤ i) :
    retained b m x n i = m i := by
  rw [retained,copiedBytes,(span.payloadPosition g lt).1,if_neg (by omega)]
  exact span.trimOutside g (by omega)

theorem SegmentAt.retain (data : SegmentAt (localBytes b m) x)
    (g : Geometry p b) (span : BlockSpan b x) (lt : n < x.data.length)
    (fit : x.offset+x.data.length ≤ 2^64) :
    SegmentAt (localBytes b (retained b m x n)) (StreamTell.retain x n) := by
  obtain ⟨a,c⟩ := span.addresses g
  obtain ⟨dst,src⟩ := span.payloadPosition g lt
  have before (k : Nat) (hi : k < x.block+24) :
      localBytes b (retained b m x n) k = trimmed b m x n (b.arena.toNat+k) := by
    rw [localBytes,retained,copiedBytes,dst,if_neg (by omega)]
  constructor
  · change readLE _ (x.block+8) 8 = x.offset+n
    have atOffset : readLE (trimmed b m x n) (blockPtr b x+8).toNat 8 = x.offset+n := by
      unfold trimmed
      rw [← BitVec.ofNat_add]
      exact wordWritten_nat (by omega)
    refine Eq.trans (readLE_agree ?_) atOffset
    intro j hj
    rw [before _ (by omega),a,← Nat.add_assoc b.arena.toNat (x.block+8) j]
  · change readLE _ (x.block+16) 8 = (x.data.drop n).length
    rw [List.length_drop]
    have atLength : readLE (shortened b m x n) (blockPtr b x+16).toNat 8 = x.data.length-n :=
      wordWritten_nat (by have := span.fits;have := g.extent;omega)
    refine Eq.trans (readLE_agree ?_) atLength
    intro j hj
    rw [before _ (by omega),c,← Nat.add_assoc b.arena.toNat (x.block+16) j,trimmed]
    exact if_neg (by simp only [a];omega)
  · change byteRun _ (x.block+24) (x.data.drop n)
    intro j hj
    rw [List.getElem_drop]
    rw [List.length_drop] at hj
    rw [localBytes,retained,copiedBytes,dst,src,← Nat.add_assoc b.arena.toNat (x.block+24) j,if_pos (by omega),
      Nat.add_sub_cancel_left,span.trimOutside g (by omega),Nat.add_assoc _ n j,Nat.add_assoc b.arena.toNat (x.block+24) (n+j)]
    exact data.payload (n+j) (by omega)

end Quic.StreamTell.Registered

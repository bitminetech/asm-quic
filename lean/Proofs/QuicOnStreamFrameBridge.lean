import Proofs.QuicOnStreamFrameWindow

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt submem)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.PeerStream.Registered (Agree)

variable {p : Profile} {b : Buffers} {mem m n : Bytes} {r : Resources b m}

theorem Geometry.sourceProtected (g : Geometry p b) {v : Address} (h : b.source.Contains v) :
    untouched p b v :=
  ⟨g.separated _ (by simp) v h,g.separated _ (by simp) v h,
    fun ok => g.separated _ (by simp) v h (submem (Geometry.scratchStack p b) ok)⟩

theorem packedRead (g : Geometry p b) {d x : Nat}
    (ok : d+8 ≤ 32) (align : d % 8 = 0) (bound : x < 2^64)
    (h : wordAt mem (arg b p d) = BitVec.ofNat 64 x) :
    readLE (SegmentAdd.Registered.view mem (b.args p)) d 8 = x := by
  have hv := congrArg BitVec.toNat h
  rw [wordAt,(argLocal g ok align).2,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show readLE mem ((b.args p).toNat+d) 8 < 2^64 from DropSpaceRecords.readBound _ _),
    Nat.mod_eq_of_lt bound] at hv
  rw [← hv]
  unfold readLE SegmentAdd.Registered.view
  simp only [Nat.add_assoc]

theorem segmentAgrees (g : Geometry p b) (o : Owned r)
    (nz : (resolved r).offset ≠ 0) (small : r.size.stop < StreamRead.streamLimit)
    (ok : creditError r = 0#64) (take : Inserts o)
    (h : CheckedLimits r n) (v : View b mem n)
    (unchanged : ∀ a : Address, untouched p b a → mem a.toNat = m a.toNat)
    (args : Packed r p mem) :
    SegmentAdd.Registered.Agrees (b.segment p) mem (segmentInput o) := by
  obtain ⟨w,_⟩ := validSegment o nz small take
  have state := (v.agree g).trans h.arena
  rw [afterLimits,if_pos ((creditOK r).mp ok)] at state
  have fit : b.state.toNat + b.extent ≤ 2^64 := g.state
  have bounds := selected_bounds r nz
  have take' : start r < r.size.stop := take
  have lim : r.size.stop < 2^62 := small
  refine ⟨⟨w⟩,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (state i hi).trans ((boundedEq b.extent (charged r)) i hi).symm
  · intro i hi
    change i < b.dataSize at hi
    have fits : b.data.toNat + b.dataSize ≤ 2^64 := g.source
    let z := BitVec.ofNat 64 (b.data.toNat+i)
    have pos : z.toNat = b.data.toNat + i := by simp only [z,BitVec.toNat_ofNat]; omega
    have source : b.source.Contains z := by simp only [Region.Contains,Buffers.source,pos]; omega
    have same := unchanged z (g.sourceProtected source)
    rw [pos] at same
    exact same.trans ((boundedEq b.dataSize (view m b.data)) i hi).symm
  · exact packedRead g (d := 0) (x := (resolved r).offset) (by decide) (by decide) (by omega) args.selectedWord
  · exact packedRead g (d := 8) (x := start r) (by decide) (by decide) (by omega) args.cursorWord
  · exact packedRead g (d := 16) (x := r.size.stop) (by decide) (by decide) (by omega) args.stopWord
  · have := r.prefixSize
    exact packedRead g (d := 24) (x := r.size.skip + (start r - r.size.offset)) (by decide) (by decide)
      (by omega) (args.shiftWord.trans (shiftEq r))

end Quic.OnStreamFrame.Registered

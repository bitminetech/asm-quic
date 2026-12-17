import Proofs.QuicStreamNewARM64Held

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem index_entry (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.count)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word (a.input.layout.base.slot i))) :
    indexEntry os a s := by
  have len := (sizes os (buffers a)).index
  have out := outputCell_fit e
  have t0 : Borrow os.profile (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (ptr (buffers a) 928) := by
    have fit : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    exact e.geometry.borrow out (by omega) (by decide)
  have t1 : Borrow os.profile (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (inputCell (buffers a)) :=
    Borrow.stack (inputCell_fit e) (cells_apart e)
  have linked := (lookup_code e r.frame).index_link
  have cv := e.geometry.leaf_valid .index len
  have away : ∀ i j, i < 40 → j < 8 → a.calls.index.actualEntry + BitVec.ofNat 64 i ≠
      outputCell (buffers a) + BitVec.ofNat 64 j :=
    fun i j hi hj => e.geometry.output_image out.read .index (i := i) (by omega) hj
  have img : Quic.StreamIndex.ARM64.HasImage a.calls.index.actualEntry s.mem := by
    intro i
    obtain ⟨aligned,exec,word⟩ := e.indexImage i
    refine ⟨aligned,(MemoryFrame.executable r.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 r.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .index
    have limit : i.val < 10 := i.isLt
    omega
  have arg0 : Quic.StreamIndex.ARM64.tablePtr s = (ptr (buffers a) 928) := r.arg0
  have arg1 : Quic.StreamIndex.ARM64.indexPtr s = (inputCell (buffers a)) := r.arg1
  have arg2 : Quic.StreamIndex.ARM64.outputPtr s = outputCell (buffers a) := r.arg2
  have witness : ∃ layout : Quic.StreamIndex.Layout (Quic.StreamIndex.ARM64.input s).table (Quic.StreamIndex.ARM64.input s).index,
    layout.stream.stateBase = s.readReg64 (.gpr 27) ∧
    Quic.StreamIndex.ARM64.tablePtr s = layout.stream.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
    (Region.mk (Quic.StreamIndex.ARM64.outputPtr s) 8).Disjoint ⟨layout.stream.stateBase, layout.stream.stateSize⟩ := by
    unfold Quic.StreamIndex.ARM64.input
    rw [arg0,arg1,arg2]
    dsimp only
    rw [r.tableWord,r.indexWord]
    exact ⟨Resources.streamLayout (p := buffers a) a.input e.geometry ok,r.state.symm,rfl,e.geometry.output_state out.read⟩
  cases os <;> refine ⟨r.live,img,r.pc,witness,r.link,
    by rw [arg0]; exact t0.aligned,
    by rw [arg1]; exact t1.aligned,
    by rw [arg2]; exact out.aligned,
    by rw [r.sp]; exact lookup_stack e,
    by rw [arg0]; exact t0.valid,
    by rw [arg1]; exact t1.valid,
    by rw [arg2]; exact out.fit,cv,
    by rw [arg0]; exact lookup_read e r.frame t0,
    by rw [arg1]; exact lookup_read e r.frame t1,
    by rw [arg2]; exact r.frame.write e _ _ (.inr out.write),
    by rw [arg0,arg2]; exact t0.apart,
    by rw [arg1,arg2]; exact t1.apart,
    by rw [arg2]; exact away,
    by rw [arg1,arg2,r.sp]; exact linked⟩

end Quic.StreamNew.ARM64

import Proofs.QuicStreamFreeARM64Grant
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem slot_entry (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.streams)
    (r : LookupReady a s a.calls.slot.actualEntry (a.calls.slot.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.table) (Quic.StreamFree.word i)) :
    slotEntry os a s := by
  have len := (sizes os (buffers a)).slot
  have out := outputCell_fit e
  have t0 : Borrow os.profile (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (ptr (buffers a) 928) := by
    have fit : 944 ≤ (buffers a).extent := a.input.room.metadata
    exact e.geometry.borrow out (by omega) (by decide)
  have t1 : Borrow os.profile (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (inputCell (buffers a)) :=
    Borrow.stack (inputCell_fit e) (cells_apart e)
  have linked := (lookup_code e r.frame).slot_link
  have cv := e.geometry.leaf_valid .slot len
  have away : ∀ i j, i < 32 → j < 8 → a.calls.slot.actualEntry + BitVec.ofNat 64 i ≠
      outputCell (buffers a) + BitVec.ofNat 64 j :=
    fun i j hi hj => e.geometry.output_image out.read .slot (i := i) (by omega) hj
  have img : Quic.StreamAt.ARM64.HasImage a.calls.slot.actualEntry s.mem := by
    intro i
    obtain ⟨aligned,exec,word⟩ := e.slotImage i
    refine ⟨aligned,(MemoryFrame.executable r.frame _ _).trans exec,?_⟩
    rw [MemoryFrame.read32 r.frame]
    · exact word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply e.geometry.text .slot
    have limit : i.val < 8 := i.isLt
    omega
  have arg0 : Quic.StreamAt.ARM64.tablePtr s = (ptr (buffers a) 928) := r.arg0
  have arg1 : Quic.StreamAt.ARM64.indexPtr s = (inputCell (buffers a)) := r.arg1
  have arg2 : Quic.StreamAt.ARM64.outputPtr s = outputCell (buffers a) := r.arg2
  have witness : ∃ layout : Quic.StreamAt.Layout (Quic.StreamAt.ARM64.input s).table (Quic.StreamAt.ARM64.input s).index,
    layout.stateBase = s.readReg64 (.gpr 27) ∧
    Quic.StreamAt.ARM64.tablePtr s = layout.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
    (Region.mk (Quic.StreamAt.ARM64.outputPtr s) 8).Disjoint ⟨layout.stateBase, layout.stateSize⟩ := by
    unfold Quic.StreamAt.ARM64.input
    rw [arg0,arg1,arg2]
    dsimp only
    rw [r.tableWord,r.indexWord]
    exact ⟨(a.input.arena e.geometry).lookup ok,r.state.symm,rfl,e.geometry.output_state out.read⟩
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
    by rw [arg2,r.sp]; exact linked⟩

end Quic.StreamFree.ARM64

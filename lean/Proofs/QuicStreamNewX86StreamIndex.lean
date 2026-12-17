import Proofs.QuicStreamNewX86Held

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem index_entry (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.count)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 5)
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
  have away : ∀ i j, i < 23 → j < 8 → a.calls.index.actualEntry + BitVec.ofNat 64 i ≠
      outputCell (buffers a) + BitVec.ofNat 64 j :=
    fun i j hi hj => e.geometry.output_image out.read .index (i := i) (by omega) hj
  have img : Quic.StreamIndex.X86_64.memoryImage a.calls.index.actualEntry s.mem =
      Quic.StreamIndex.Registered.image os.profile := by
    rw [← e.indexImage]
    apply List.map_congr_left
    intro i hi
    have limit := List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (r.frame _ (e.geometry.text .index (n := i) (by omega)))
  have can : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [r.link,e.link.indexPC e.incoming.1,BitVec.add_assoc]
    have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
    rw [← entry]
    cases os <;> exact code_canonical e 241 (by decide)
  have st := nested_slot e
  have write : ∀ i < 8, a.writable (outputCell (buffers a) + BitVec.ofNat 64 i) :=
    fun i hi => (e.writable _ (.inr
      (Quic.HeapAlloc.Registered.offset_in e.geometry.stackValidWrite out.write hi))).1
  have read : ∀ i < 8, a.readable ((buffers a).sp - 112 + BitVec.ofNat 64 i) :=
    fun i hi => (e.readable _ (.inr (.inr
      (Quic.HeapAlloc.Registered.offset_in e.geometry.stackValid st.read hi)))).1
  have exec : ∀ i < 23, a.executable (a.calls.index.actualEntry + BitVec.ofNat 64 i) :=
    fun i hi => (e.codeExecutable _ (Part.member .index _ _) _
      (e.geometry.site .index (d := i) (by omega))).1
  have witness : ∃ layout : Quic.StreamIndex.Layout (Quic.StreamIndex.X86_64.input s).table (Quic.StreamIndex.X86_64.input s).index,
    layout.stream.stateBase = s.regs.r15 ∧ s.regs.rdi = layout.stream.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
    (Region.mk s.regs.rdx 8).Disjoint ⟨layout.stream.stateBase, layout.stream.stateSize⟩ := by
    unfold Quic.StreamIndex.X86_64.input
    rw [r.arg0,r.arg1,r.arg2]
    dsimp only
    rw [r.tableWord,r.indexWord]
    exact ⟨Resources.streamLayout (p := buffers a) a.input e.geometry ok,r.state.symm,rfl,e.geometry.output_state out.read⟩
  cases os <;> refine ⟨⟨a.readable,a.writable,a.executable,r.live,img,r.pc,witness,r.link,can,
    by rw [r.arg0]; exact t0.aligned,
    by rw [r.arg1]; exact t1.aligned,
    by rw [r.arg2]; exact out.aligned,
    by rw [r.sp]; exact lookup_stack e,r.df,
    by rw [r.arg0]; exact t0.valid,
    by rw [r.arg1]; exact t1.valid,
    by rw [r.arg2]; exact out.fit,
    by rw [r.sp]; exact st.fit,cv,
    by rw [r.arg0]; exact lookup_read e t0,
    by rw [r.arg1]; exact lookup_read e t1,
    by rw [r.arg2]; exact write,
    by rw [r.sp]; exact read,exec,
    by rw [r.arg0,r.arg2]; exact t0.apart,
    by rw [r.arg1,r.arg2]; exact t1.apart,
    by rw [r.arg2,r.sp]; exact lookup_separate (buffers a),
    by rw [r.arg2]; exact away,
    by rw [r.arg1,r.arg2,r.sp,lookup_rsp]; exact linked⟩,rfl,rfl,rfl⟩

end Quic.StreamNew.X86_64

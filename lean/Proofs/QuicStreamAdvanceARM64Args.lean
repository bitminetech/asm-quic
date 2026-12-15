import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Dispatch
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def argTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 60,4,[]⟩,
   ⟨pcAt p 64,4,[]⟩,
   ⟨pcAt p 68,4,[(.write,frame p + 32,16)]⟩,
   ⟨pcAt p 72,4,[]⟩]

theorem argTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ argTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [argTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 60 (by decide)
    simp
  · apply siteBound g 64 (by decide)
    simp
  · apply siteBound g 68 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 32 16 (by decide) (by decide))
  · apply siteBound g 72 (by decide)
    simp

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : Located a s 60)
    (base : reg s 9 = streamPtr a) :
    ∃ t, Segment a d (argTrace (buffers a) (streamKey a)) s t ∧
      Located a t 76 ∧ Control a t ∧ t.mem = request (buffers a) s.mem ∧
      reg t 0 = listPtr (buffers a) (streamKey a) ∧ reg t 1 = nestedOffset (buffers a) := by
  let p := buffers a
  let u := scalar s 15
  let v := scalar u 16
  let w := scalar v 17
  let t := scalar w 18
  have cu : Control a u := ctl.put 0 (by decide) (reg s 9 + 200)
  have cv : Control a v := cu.put 1 (by decide) 6
  have pu : u.pc = pcAt p 64 := nextPC (show s.pc = pcAt p 60 from pc)
  have pv : v.pc = pcAt p 68 := nextPC pu
  have pw : w.pc = pcAt p 72 := nextPC pv
  have sp : v.sp = frame p := cv.sp
  have add : frame p + 32 + 8 = frame p + 40 := by bv_omega
  have mem : w.mem = request p s.mem := by
    change (s.mem.write64 (v.sp + 32) 0).write64 (v.sp + 32 + 8) 6 = _
    rw [sp,add];rfl
  have g := e.geometry
  have cw : Control a w := by
    refine ⟨cv.sp,cv.live,cv.vregs,cv.fp,cv.regs,?_,?_⟩
    · rw [mem]
      apply ctl.memory.trans
      apply (requestFrame g s.mem).weaken
      intro q h
      apply Or.inr
      rw [stackWrite_arm,← stackRead_arm]; exact h
    · rw [mem];exact requestSaved e ctl
  have grant : Grant v 17 := by
    change v.spAligned = true ∧ s.mem.canWrite (v.sp+32) 8 = true ∧ s.mem.canWrite (v.sp+32+8) 8 = true
    rw [sp,add,ctl.memory.writeable,ctl.memory.writeable]
    refine ⟨spAligned_of_mod _ (sp.symm ▸ frame_mod g e.stackAligned),e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · rw [stackWrite_arm,← stackRead_arm];exact stack_inside g (off := 32) (by decide) (by decide)
    · rw [stackWrite_arm,← stackRead_arm];exact stack_inside g (off := 40) (by decide) (by decide)
  have path : Steps p.entry p.heapEntry (argTrace p (streamKey a)) s t := by
    have img := ctl.image e
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨15,by decide⟩ img ctl.live pc trivial
      (scalarStep (s := u) ⟨16,by decide⟩ img cu.live pu trivial
        (scalarStep (s := v) ⟨17,by decide⟩ img cv.live pv grant
          (scalarStep (s := w) ⟨18,by decide⟩ (cw.image e) cw.live pw trivial (.stop t))))
    simpa only [observe,argTrace,sp] using exec
  refine ⟨t,Segment.straight path (argTraceSafe g (tableFit a)),nextPC pw,
    cw.put 1 (by decide) (w.sp + 32),mem,?_,?_⟩
  · change reg s 9 + 200 = _
    rw [base];exact field _ _ 200
  · change w.sp + 32 = _
    rw [cw.sp];rfl

end Quic.StreamAdvance.ARM64

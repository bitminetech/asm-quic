import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Covered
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

def writeFlagsTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 196,4,[(.write,streamAddress p k + 48,8)]⟩]

theorem writeFlagsTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ writeFlagsTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [writeFlagsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 196 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 48 8 (by decide) (by decide))

theorem writeFlags (e : Loaded l a) (ctl : Control a s) (pc : Located a s 196)
    (view : View (buffers a) (arena a s) m)
    (base : reg s 9 = streamPtr a)
    {v : Address} (word : reg s 10 = v) :
    ∃ t, Segment a d (writeFlagsTrace (buffers a) (streamKey a)) s t ∧
      Located a t 200 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 48) 8 v.toNat).apply m) ∧
      reg t 9 = streamPtr a := by
  let p := buffers a
  have fit := fieldRoom a (o := 48) (by decide)
  have safe := writeFlagsTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 48 = p.state + BitVec.ofNat 64 (streamKey a + 48) := field _ _ 48
  let t := scalar s 49
  have path : Steps p.entry p.heapEntry (writeFlagsTrace p (streamKey a)) s t := by
    have grant : Grant s 49 := by
      change s.mem.canWrite (reg s 9 + 48) 8 = true
      rw [base];exact fieldWrite e ctl 48 (by decide)
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨49,by decide⟩
      (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,writeFlagsTrace,base] using exec
  have mem : t.mem = s.mem.write64 (p.state + BitVec.ofNat 64 (streamKey a + 48)) v := by
    change s.mem.write64 (reg s 9 + 48) (reg s 10) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 196 from pc),
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,state,ctl.saved.stateWrite e.geometry changed⟩,?_,base⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.ARM64

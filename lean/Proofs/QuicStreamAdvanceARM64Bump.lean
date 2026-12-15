import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Select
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

theorem arena_store (p : Buffers) (m : Memory) (valid : p.stateRegion.Valid)
    {off value : Nat} (fit : off + 8 ≤ p.extent) (small : value < 2^64) :
    stateBytes (bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0, p.state, 0, 0, 0, 0, p.extent⟩
  have formula := Quic.HeapAlloc.ARM64.state_write64_word (p := q) m off value valid fit small
  have relocated := Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off, 8, value⟩]
  change stateBytes ((Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m)) p = _
    at relocated
  rw [show bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value)) =
    (Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m) from formula]
  exact relocated

def bumpTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 56,4,[(.write,streamAddress p k + 112,8)]⟩]

theorem bumpTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ bumpTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 56 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))

theorem writeEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 56)
    (view : View (buffers a) (arena a s) m)
    (base : reg s 9 = streamPtr a)
    {v : Address} (word : reg s 13 = v) :
    ∃ t, Segment a d (bumpTrace (buffers a) (streamKey a)) s t ∧
      Located a t 60 ∧ Control a t ∧
      View (buffers a) (arena a t) ((bump (streamKey a) v).apply m) ∧
      reg t 9 = streamPtr a := by
  let p := buffers a
  have fit := fieldRoom a (o := 112) (by decide)
  have safe := bumpTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 112 = p.state + BitVec.ofNat 64 (streamKey a + 112) := field _ _ 112
  let t := scalar s 14
  have path : Steps p.entry p.heapEntry (bumpTrace p (streamKey a)) s t := by
    have grant : Grant s 14 := by
      change s.mem.canWrite (reg s 9 + 112) 8 = true
      rw [base];exact fieldWrite e ctl 112 (by decide)
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨14,by decide⟩
      (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,bumpTrace,base] using exec
  have mem : t.mem = s.mem.write64 (p.state + BitVec.ofNat 64 (streamKey a + 112)) v := by
    change s.mem.write64 (reg s 9 + 112) (reg s 13) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 56 from pc),
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,state,ctl.saved.stateWrite e.geometry changed⟩,?_,base⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.ARM64

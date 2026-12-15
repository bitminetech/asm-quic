import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Probe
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

structure Held (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : reg s 9 = streamPtr a
  offset : reg s 10 = BitVec.ofNat 64 off
  state : reg s 0 = (buffers a).state

def moveBaseTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 128,4,[(.write,streamAddress p k + 88,8)]⟩]

theorem moveBaseTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveBaseTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [moveBaseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 128 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 88 8 (by decide) (by decide))

theorem moveBase (e : Loaded l a) (ctl : Control a s) (pc : Located a s 128)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off) (ptr : reg s 11 = chunkPtr (buffers a) off)
    {v : Address} (word : reg s 12 = v) :
    ∃ t, Segment a d (moveBaseTrace (buffers a) (streamKey a)) s t ∧
      Located a t 132 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 88) 8 v.toNat).apply m) ∧
      Held a t off ∧ reg t 11 = chunkPtr (buffers a) off := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 88) (by decide)
  have safe := moveBaseTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 88 = p.state + BitVec.ofNat 64 (streamKey a + 88) := field _ _ 88
  let t := scalar s 32
  have path : Steps p.entry p.heapEntry (moveBaseTrace p (streamKey a)) s t := by
    have grant : Grant s 32 := by
      change s.mem.canWrite (reg s 9 + 88) 8 = true
      rw [base];exact fieldWrite e ctl 88 (by decide)
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨32,by decide⟩
      (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,moveBaseTrace,base] using exec
  have mem : t.mem = s.mem.write64 (p.state + BitVec.ofNat 64 (streamKey a + 88)) v := by
    change s.mem.write64 (reg s 9 + 88) (reg s 12) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 128 from pc),
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩,ptr⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

def moveHeadTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 136,4,[(.write,streamAddress p k + 72,8)]⟩]

theorem moveHeadTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveHeadTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [moveHeadTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 136 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))

theorem moveHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 136)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    {v : Address} (word : reg s 11 = v) :
    ∃ t, Segment a d (moveHeadTrace (buffers a) (streamKey a)) s t ∧
      Located a t 140 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 72) 8 v.toNat).apply m) ∧
      Held a t off ∧ reg t 11 = v := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 72) (by decide)
  have safe := moveHeadTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 72 = p.state + BitVec.ofNat 64 (streamKey a + 72) := field _ _ 72
  let t := scalar s 34
  have path : Steps p.entry p.heapEntry (moveHeadTrace p (streamKey a)) s t := by
    have grant : Grant s 34 := by
      change s.mem.canWrite (reg s 9 + 72) 8 = true
      rw [base];exact fieldWrite e ctl 72 (by decide)
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨34,by decide⟩
      (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,moveHeadTrace,base] using exec
  have mem : t.mem = s.mem.write64 (p.state + BitVec.ofNat 64 (streamKey a + 72)) v := by
    change s.mem.write64 (reg s 9 + 72) (reg s 11) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 136 from pc),
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩,word⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

def zeroTailTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 144,4,[(.write,streamAddress p k + 80,8)]⟩]

theorem zeroTailTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ zeroTailTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [zeroTailTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 144 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 80 8 (by decide) (by decide))

theorem zeroTail (e : Loaded l a) (ctl : Control a s) (pc : Located a s 144)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    :
    ∃ t, Segment a d (zeroTailTrace (buffers a) (streamKey a)) s t ∧
      Located a t 148 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 80) 8 (0 : Address).toNat).apply m) ∧
      Held a t off := by
  let v : Address := 0
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 80) (by decide)
  have safe := zeroTailTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 80 = p.state + BitVec.ofNat 64 (streamKey a + 80) := field _ _ 80
  let t := scalar s 36
  have path : Steps p.entry p.heapEntry (zeroTailTrace p (streamKey a)) s t := by
    have grant : Grant s 36 := by
      change s.mem.canWrite (reg s 9 + 80) 8 = true
      rw [base];exact fieldWrite e ctl 80 (by decide)
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨36,by decide⟩
      (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,zeroTailTrace,base] using exec
  have mem : t.mem = s.mem.write64 (p.state + BitVec.ofNat 64 (streamKey a + 80)) v := by
    change s.mem.write64 (reg s 9 + 80) v = _
    rw [base,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 144 from pc),
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.ARM64

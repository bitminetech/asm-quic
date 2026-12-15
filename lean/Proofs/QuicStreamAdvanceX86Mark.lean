import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Probe
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

structure Held (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : s.regs.rcx = streamPtr a
  offset : s.regs.rdx = BitVec.ofNat 64 off
  state : s.regs.rdi = (buffers a).state

def moveBaseTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 132,4,[(.write,streamAddress p k + 88,8)]⟩]

theorem moveBaseTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveBaseTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [moveBaseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 132 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 88 8 (by decide) (by decide))

theorem moveBase (e : Loaded l a) (ctl : Control a s) (pc : Located a s 132)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    {v : Address} (word : s.regs.rax = v) :
    ∃ t, Segment a d (moveBaseTrace (buffers a) (streamKey a)) s t ∧
      Located a t 136 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 88) 8 v.toNat).apply m) ∧
      Held a t off := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 88) (by decide)
  have safe := moveBaseTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 88 = p.state + BitVec.ofNat 64 (streamKey a + 88) := field _ _ 88
  let t := scalar p.entry s 132
  have path : Steps p.entry p.heapEntry (moveBaseTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,moveBaseTrace,base] using exec
  have mem : t.mem = s.mem.writeSize .q (p.state + BitVec.ofNat 64 (streamKey a + 88)) v := by
    change s.mem.writeSize .q (s.regs.rcx + 88) (s.regs.rax) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,rfl,
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

def moveHeadTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 140,4,[(.write,streamAddress p k + 72,8)]⟩]

theorem moveHeadTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveHeadTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [moveHeadTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 140 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))

theorem moveHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 140)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    {v : Address} (word : s.regs.rax = v) :
    ∃ t, Segment a d (moveHeadTrace (buffers a) (streamKey a)) s t ∧
      Located a t 144 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 72) 8 v.toNat).apply m) ∧
      Held a t off ∧ t.regs.rax = v := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 72) (by decide)
  have safe := moveHeadTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 72 = p.state + BitVec.ofNat 64 (streamKey a + 72) := field _ _ 72
  let t := scalar p.entry s 140
  have path : Steps p.entry p.heapEntry (moveHeadTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,moveHeadTrace,base] using exec
  have mem : t.mem = s.mem.writeSize .q (p.state + BitVec.ofNat 64 (streamKey a + 72)) v := by
    change s.mem.writeSize .q (s.regs.rcx + 72) (s.regs.rax) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,rfl,
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩,word⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

def zeroTailTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 149,4,[(.write,streamAddress p k + 80,8)]⟩]

theorem zeroTailTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ zeroTailTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [zeroTailTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 149 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 80 8 (by decide) (by decide))

theorem zeroTail (e : Loaded l a) (ctl : Control a s) (pc : Located a s 149)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    {v : Address} (word : s.regs.rax = v) :
    ∃ t, Segment a d (zeroTailTrace (buffers a) (streamKey a)) s t ∧
      Located a t 153 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 80) 8 v.toNat).apply m) ∧
      Held a t off := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 80) (by decide)
  have safe := zeroTailTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 80 = p.state + BitVec.ofNat 64 (streamKey a + 80) := field _ _ 80
  let t := scalar p.entry s 149
  have path : Steps p.entry p.heapEntry (zeroTailTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,zeroTailTrace,base] using exec
  have mem : t.mem = s.mem.writeSize .q (p.state + BitVec.ofNat 64 (streamKey a + 80)) v := by
    change s.mem.writeSize .q (s.regs.rcx + 80) (s.regs.rax) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,rfl,
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,state,ctl.saved.stateWrite e.geometry changed⟩,?_,⟨base,held.offset,held.state⟩⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.X86_64

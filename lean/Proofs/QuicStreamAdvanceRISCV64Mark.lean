import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Probe
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

structure Held (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  base : HasWord s 5 (streamPtr a)
  offset : HasWord s 6 (BitVec.ofNat 64 off)
  state : HasWord s 10 (buffers a).state

def moveBaseTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 102 [(.write,streamAddress p k + 88,8)]]

theorem moveBaseTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveBaseTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [moveBaseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 102 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 88 8 (by decide) (by decide))

theorem moveBase (e : Loaded l a) (ctl : Control a s) (pc : Located a s 102)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off) (ptr : HasWord s 7 (chunkPtr (buffers a) off))
    {v : Address} (word : HasWord s 12 v) :
    ∃ t, Segment a d (moveBaseTrace (buffers a) (streamKey a)) s t ∧
      Located a t 106 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 88) 8 v.toNat).apply m) ∧
      Held a t off ∧ HasWord t 7 (chunkPtr (buffers a) off) := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 88) (by decide)
  have safe := moveBaseTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 88 = p.state + BitVec.ofNat 64 (streamKey a + 88) := field _ _ 88
  have scope := (canField e (o := 88) (by decide) (by decide)).2
  have step := one_store8 (base := 5) (src := 12) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ _ (streamPtr a + 88) base word 88 (by rfl) (by rfl)
    scope scope.2.1
  have obs : observe (address l.actualEntry 102) 102 s =
      event p 102 [(.write,streamPtr a + 88,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have b : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,b,Option.getD_some]
  obtain ⟨run,atEnd⟩ := step
  rw [obs] at run
  have bound : (streamPtr a + 88).toNat + 8 ≤ 2^64 := by
    rw [loc]; exact (stateFit e.geometry fit).2.2
  have mem := storeBytes (s := s) e bound scope 102 v rfl
  have changed : MemoryFrame p.stateRegion.Contains (bytes a s) (written (bytes a s) (streamPtr a + 88) v) := by
    rw [loc];exact MemoryFrame.store _ _ _ (stateFit e.geometry fit).1
  refine ⟨_,Segment.straight (rawPath e run) safe,locateAt e atEnd,
    ⟨atEnd.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,?_,
    ⟨store_keeps base (by decide) (by decide),store_keeps held.offset (by decide) (by decide),
      store_keeps held.state (by decide) (by decide)⟩,store_keeps ptr (by decide) (by decide)⟩
  · rw [mem]; exact ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite e.geometry changed
  · unfold arena
    rw [mem,loc]
    have eq := arenaStore e.geometry (bytes a s) fit v.isLt
    rw [BitVec.ofNat_toNat] at eq
    rw [show stateBytes (written (bytes a s) (p.state + BitVec.ofNat 64 (streamKey a + 88)) v) p = _ from eq]
    exact view.write _

def moveHeadTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 110 [(.write,streamAddress p k + 72,8)]]

theorem moveHeadTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveHeadTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [moveHeadTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 110 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))

theorem moveHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 110)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    {v : Address} (word : HasWord s 7 v) :
    ∃ t, Segment a d (moveHeadTrace (buffers a) (streamKey a)) s t ∧
      Located a t 114 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 72) 8 v.toNat).apply m) ∧
      Held a t off ∧ HasWord t 7 v := by
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 72) (by decide)
  have safe := moveHeadTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 72 = p.state + BitVec.ofNat 64 (streamKey a + 72) := field _ _ 72
  have scope := (canField e (o := 72) (by decide) (by decide)).2
  have step := one_store8 (base := 5) (src := 7) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ _ (streamPtr a + 72) base word 72 (by rfl) (by rfl)
    scope scope.2.1
  have obs : observe (address l.actualEntry 110) 110 s =
      event p 110 [(.write,streamPtr a + 72,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have b : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,b,Option.getD_some]
  obtain ⟨run,atEnd⟩ := step
  rw [obs] at run
  have bound : (streamPtr a + 72).toNat + 8 ≤ 2^64 := by
    rw [loc]; exact (stateFit e.geometry fit).2.2
  have mem := storeBytes (s := s) e bound scope 110 v rfl
  have changed : MemoryFrame p.stateRegion.Contains (bytes a s) (written (bytes a s) (streamPtr a + 72) v) := by
    rw [loc];exact MemoryFrame.store _ _ _ (stateFit e.geometry fit).1
  refine ⟨_,Segment.straight (rawPath e run) safe,locateAt e atEnd,
    ⟨atEnd.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,?_,
    ⟨store_keeps base (by decide) (by decide),store_keeps held.offset (by decide) (by decide),
      store_keeps held.state (by decide) (by decide)⟩,store_keeps word (by decide) (by decide)⟩
  · rw [mem]; exact ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite e.geometry changed
  · unfold arena
    rw [mem,loc]
    have eq := arenaStore e.geometry (bytes a s) fit v.isLt
    rw [BitVec.ofNat_toNat] at eq
    rw [show stateBytes (written (bytes a s) (p.state + BitVec.ofNat 64 (streamKey a + 72)) v) p = _ from eq]
    exact view.write _

def zeroTailTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 118 [(.write,streamAddress p k + 80,8)]]

theorem zeroTailTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ zeroTailTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [zeroTailTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 118 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 80 8 (by decide) (by decide))

theorem zeroTail (e : Loaded l a) (ctl : Control a s) (pc : Located a s 118)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    :
    ∃ t, Segment a d (zeroTailTrace (buffers a) (streamKey a)) s t ∧
      Located a t 122 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 80) 8 (0 : Address).toNat).apply m) ∧
      Held a t off := by
  let v : Address := 0
  have base := held.base
  let p := buffers a
  have fit := fieldRoom a (o := 80) (by decide)
  have safe := zeroTailTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 80 = p.state + BitVec.ofNat 64 (streamKey a + 80) := field _ _ 80
  have scope := (canField e (o := 80) (by decide) (by decide)).2
  have step := one_store8 (base := 5) (src := 0) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ _ (streamPtr a + 80) base (by rfl) 80 (by rfl) (by rfl)
    scope scope.2.1
  have obs : observe (address l.actualEntry 118) 118 s =
      event p 118 [(.write,streamPtr a + 80,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have b : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,b,Option.getD_some]
  obtain ⟨run,atEnd⟩ := step
  rw [obs] at run
  have bound : (streamPtr a + 80).toNat + 8 ≤ 2^64 := by
    rw [loc]; exact (stateFit e.geometry fit).2.2
  have mem := storeBytes (s := s) e bound scope 118 v rfl
  have changed : MemoryFrame p.stateRegion.Contains (bytes a s) (written (bytes a s) (streamPtr a + 80) v) := by
    rw [loc];exact MemoryFrame.store _ _ _ (stateFit e.geometry fit).1
  refine ⟨_,Segment.straight (rawPath e run) safe,locateAt e atEnd,
    ⟨atEnd.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,?_,
    ⟨store_keeps base (by decide) (by decide),store_keeps held.offset (by decide) (by decide),
      store_keeps held.state (by decide) (by decide)⟩⟩
  · rw [mem]; exact ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite e.geometry changed
  · unfold arena
    rw [mem,loc]
    have eq := arenaStore e.geometry (bytes a s) fit v.isLt
    rw [BitVec.ofNat_toNat] at eq
    rw [show stateBytes (written (bytes a s) (p.state + BitVec.ofNat 64 (streamKey a + 80)) v) p = _ from eq]
    exact view.write _

end Quic.StreamAdvance.RISCV64

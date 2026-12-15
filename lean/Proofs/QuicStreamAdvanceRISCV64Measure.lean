import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Size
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

theorem measure (e : Loaded l a) (ctl : Control a s) (pc : Located a s 78)
    (view : View (buffers a) (arena a s) m) {off : Nat} (room : off+16 ≤ (buffers a).extent)
    (align : off % 8 = 0) (base : HasWord s 5 (streamPtr a))
    (head : HasWord s 6 (BitVec.ofNat 64 off)) :
    ∃ t, Segment a d (sizeTrace (buffers a) (streamKey a) off) s t ∧
      Located a t 98 ∧
      Control a t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (streamPtr a) ∧
      HasWord t 6 (BitVec.ofNat 64 off) ∧
      HasWord t 10 (buffers a).state ∧
      HasWord t 7 (chunkPtr (buffers a) off) ∧
      HasWord t 12 (BitVec.ofNat 64 (boundary (streamKey a) m off)) ∧
      HasWord t 13 (frontier (streamKey a) m) := by
  let p := buffers a
  let k := streamKey a
  have safe := sizeTraceSafe e.geometry room (tableFit a)
  have scope : canRead p (chunkPtr p off + 8) 8 := by
    rw [show chunkPtr p off + 8 = ptr p (off+8) from field _ _ 8]
    exact (stateScope e.geometry (d := off+8) room (by omega)).1
  have op78 := one_load8 (src := 2) (dst := 10) e (locate e ctl pc) (by decide) (by decide)
    (by decide) _ ctl.sp 0 (by rfl) (slot p 0) (by rfl) (stackScope e 0 (by decide) (by decide)).1
  have obs78 : observe (address l.actualEntry 78) 78 s = event p 78 [(.read,slot p 0,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s.regs.get? .x2 = some (frame p) := ctl.sp
    simp only [observe,reg,word,Option.getD_some]
    rw [show slot p 0 = frame p from BitVec.add_zero _]
  obtain ⟨run78,at78⟩ := op78
  rw [obs78] at run78
  have value78 : mappedBytes (mapping a s) (slot p 0) 8 = p.state := by
    rw [mappedWord (stackFit e.geometry (d := 0) (by decide)).2.2 (rfl : bytes a s = bytes a s)]
    exact ctl.saved.state
  rw [value78] at run78 at78
  let s78 := regStep l.actualEntry 78 s 10 (p.state)
  have pc80 : At (a := a) l s78 80 := at78
  have mem78 : bytes a s78 = bytes a s := bytes_mem_congr (s := s78) (t := s) rfl
  have w78_2 : HasWord s78 2 (frame p) := regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have w78_5 : HasWord s78 5 (streamPtr a) := regStep_keeps base (by decide) (by decide) (by decide)
  have w78_6 : HasWord s78 6 (BitVec.ofNat 64 off) := regStep_keeps head (by decide) (by decide) (by decide)
  have w78_10 : HasWord s78 10 (p.state) := word_set (by decide) _
  have op80 := one_add (lhs := 10) (rhs := 6) (dst := 7) e pc80 (by decide) (by decide)
    (by decide) (by decide) _ _ w78_10 w78_6 (by rfl)
  have obs80 : observe (address l.actualEntry 80) 80 s78 = event p 80 := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    rfl
  obtain ⟨run80,at80⟩ := op80
  rw [obs80] at run80
  let s80 := regStep l.actualEntry 80 s78 7 (chunkPtr p off)
  have pc84 : At (a := a) l s80 84 := at80
  have mem80 : bytes a s80 = bytes a s := bytes_mem_congr (s := s80) (t := s) rfl
  have w80_2 : HasWord s80 2 (frame p) := regStep_keeps w78_2 (by decide) (by decide) (by decide)
  have w80_5 : HasWord s80 5 (streamPtr a) := regStep_keeps w78_5 (by decide) (by decide) (by decide)
  have w80_6 : HasWord s80 6 (BitVec.ofNat 64 off) := regStep_keeps w78_6 (by decide) (by decide) (by decide)
  have w80_7 : HasWord s80 7 (chunkPtr p off) := word_set (by decide) _
  have w80_10 : HasWord s80 10 (p.state) := regStep_keeps w78_10 (by decide) (by decide) (by decide)
  have op84 := one_load8 (src := 7) (dst := 12) e pc84 (by decide)
    (by decide) (by decide) _ w80_7 8 (by rfl) (chunkPtr p off + 8) (by rfl) scope
  have obs84 : observe (address l.actualEntry 84) 84 s80 = event p 84 [(.read,chunkPtr p off + 8,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s80.regs.get? .x7 = some (chunkPtr p off) := w80_7
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run84,at84⟩ := op84
  rw [obs84] at run84
  have value84 : mappedBytes (mapping a s80) (chunkPtr p off + 8) 8 = BitVec.ofNat 64 (chunkSize m off) :=
    readChunk e (show View p (arena a s80) m by unfold arena;rw [mem80];exact view) room
  rw [value84] at run84 at84
  let s84 := regStep l.actualEntry 84 s80 12 (BitVec.ofNat 64 (chunkSize m off))
  have pc88 : At (a := a) l s84 88 := at84
  have mem84 : bytes a s84 = bytes a s := bytes_mem_congr (s := s84) (t := s) rfl
  have w84_2 : HasWord s84 2 (frame p) := regStep_keeps w80_2 (by decide) (by decide) (by decide)
  have w84_5 : HasWord s84 5 (streamPtr a) := regStep_keeps w80_5 (by decide) (by decide) (by decide)
  have w84_6 : HasWord s84 6 (BitVec.ofNat 64 off) := regStep_keeps w80_6 (by decide) (by decide) (by decide)
  have w84_7 : HasWord s84 7 (chunkPtr p off) := regStep_keeps w80_7 (by decide) (by decide) (by decide)
  have w84_10 : HasWord s84 10 (p.state) := regStep_keeps w80_10 (by decide) (by decide) (by decide)
  have w84_12 : HasWord s84 12 (BitVec.ofNat 64 (chunkSize m off)) := word_set (by decide) _
  have op88 := readStream (dst := 13) e pc88 (by decide) (by decide) w84_5
    (show View p (arena a s84) m by unfold arena;rw [mem84];exact view) 88 (by decide) (by decide) (by rfl) (by rfl)
  have obs88 : observe (address l.actualEntry 88) 88 s84 = event p 88 [(.read,streamPtr a + 88,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s84.regs.get? .x5 = some (streamPtr a) := w84_5
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run88,at88⟩ := op88
  rw [obs88] at run88
  let s88 := regStep l.actualEntry 88 s84 13 (readWord m (k+88))
  have pc92 : At (a := a) l s88 92 := at88
  have mem88 : bytes a s88 = bytes a s := bytes_mem_congr (s := s88) (t := s) rfl
  have w88_2 : HasWord s88 2 (frame p) := regStep_keeps w84_2 (by decide) (by decide) (by decide)
  have w88_5 : HasWord s88 5 (streamPtr a) := regStep_keeps w84_5 (by decide) (by decide) (by decide)
  have w88_6 : HasWord s88 6 (BitVec.ofNat 64 off) := regStep_keeps w84_6 (by decide) (by decide) (by decide)
  have w88_7 : HasWord s88 7 (chunkPtr p off) := regStep_keeps w84_7 (by decide) (by decide) (by decide)
  have w88_10 : HasWord s88 10 (p.state) := regStep_keeps w84_10 (by decide) (by decide) (by decide)
  have w88_12 : HasWord s88 12 (BitVec.ofNat 64 (chunkSize m off)) := regStep_keeps w84_12 (by decide) (by decide) (by decide)
  have w88_13 : HasWord s88 13 (readWord m (k+88)) := word_set (by decide) _
  have op92 := one_add (lhs := 12) (rhs := 13) (dst := 12) e pc92 (by decide)
    (by decide) (by decide) (by decide) _ _ w88_12 w88_13 (by rfl)
  have obs92 : observe (address l.actualEntry 92) 92 s88 = event p 92 := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    rfl
  obtain ⟨run92,at92⟩ := op92
  rw [obs92] at run92
  have value92 : BitVec.ofNat 64 (chunkSize m off) + readWord m (k+88) =
      BitVec.ofNat 64 (boundary k m off) := by rw [BitVec.add_comm,sumBoundary]
  rw [value92] at run92 at92
  let s92 := regStep l.actualEntry 92 s88 12 (BitVec.ofNat 64 (boundary k m off))
  have pc94 : At (a := a) l s92 94 := at92
  have mem92 : bytes a s92 = bytes a s := bytes_mem_congr (s := s92) (t := s) rfl
  have w92_2 : HasWord s92 2 (frame p) := regStep_keeps w88_2 (by decide) (by decide) (by decide)
  have w92_5 : HasWord s92 5 (streamPtr a) := regStep_keeps w88_5 (by decide) (by decide) (by decide)
  have w92_6 : HasWord s92 6 (BitVec.ofNat 64 off) := regStep_keeps w88_6 (by decide) (by decide) (by decide)
  have w92_7 : HasWord s92 7 (chunkPtr p off) := regStep_keeps w88_7 (by decide) (by decide) (by decide)
  have w92_10 : HasWord s92 10 (p.state) := regStep_keeps w88_10 (by decide) (by decide) (by decide)
  have w92_12 : HasWord s92 12 (BitVec.ofNat 64 (boundary k m off)) := word_set (by decide) _
  have w92_13 : HasWord s92 13 (readWord m (k+88)) := regStep_keeps w88_13 (by decide) (by decide) (by decide)
  have op94 := readStream (dst := 13) e pc94 (by decide) (by decide) w92_5
    (show View p (arena a s92) m by unfold arena;rw [mem92];exact view) 112 (by decide) (by decide) (by rfl) (by rfl)
  have obs94 : observe (address l.actualEntry 94) 94 s92 = event p 94 [(.read,streamPtr a + 112,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s92.regs.get? .x5 = some (streamPtr a) := w92_5
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run94,at94⟩ := op94
  rw [obs94] at run94
  let s94 := regStep l.actualEntry 94 s92 13 (frontier k m)
  have pc98 : At (a := a) l s94 98 := at94
  have mem94 : bytes a s94 = bytes a s := bytes_mem_congr (s := s94) (t := s) rfl
  have w94_2 : HasWord s94 2 (frame p) := regStep_keeps w92_2 (by decide) (by decide) (by decide)
  have w94_5 : HasWord s94 5 (streamPtr a) := regStep_keeps w92_5 (by decide) (by decide) (by decide)
  have w94_6 : HasWord s94 6 (BitVec.ofNat 64 off) := regStep_keeps w92_6 (by decide) (by decide) (by decide)
  have w94_7 : HasWord s94 7 (chunkPtr p off) := regStep_keeps w92_7 (by decide) (by decide) (by decide)
  have w94_10 : HasWord s94 10 (p.state) := regStep_keeps w92_10 (by decide) (by decide) (by decide)
  have w94_12 : HasWord s94 12 (BitVec.ofNat 64 (boundary k m off)) := regStep_keeps w92_12 (by decide) (by decide) (by decide)
  have w94_13 : HasWord s94 13 (frontier k m) := word_set (by decide) _
  have run := steps_append run78 (steps_append run80 (steps_append run84 (steps_append run88 (steps_append run92 (run94)))))
  exact ⟨s94,Segment.straight (rawPath e run) safe,locateAt e pc98,
    ctl.same pc98.frame w94_2 mem94,mem94,w94_5,w94_6,w94_10,w94_7,w94_12,w94_13⟩

end Quic.StreamAdvance.RISCV64

import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Seen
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

def coveredTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 140 [(.read,streamAddress p k + 112,8)],
   event p 144 [(.read,streamAddress p k + 96,8)],
   event p 148]

theorem coveredTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ coveredTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [coveredTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 140 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 144 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 96 8 (by decide) (by decide))
  · apply siteBound g 148 (by decide)
    simp

theorem covered (e : Loaded l a) (ctl : Control a s) (pc : Located a s 140)
    (view : View (buffers a) (arena a s) m) (base : HasWord s 5 (streamPtr a)) :
    ∃ t, Segment a d (coveredTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < readLE m (writtenField (streamKey a)) 8 then 164 else 152) ∧
      Control a t ∧ bytes a t = bytes a s ∧ HasWord t 5 (streamPtr a) := by
  let p := buffers a
  let k := streamKey a
  have safe := coveredTraceSafe e.geometry (tableFit a)
  let f := frontier (streamKey a) m
  let written := readWord m (writtenField (streamKey a))
  have count : written.toNat = readLE m (writtenField (streamKey a)) 8 := wordNat _ _
  have op140 := readStream (dst := 6) e (locate e ctl pc) (by decide) (by decide) base
    view 112 (by decide) (by decide) (by rfl) (by rfl)
  have obs140 : observe (address l.actualEntry 140) 140 s = event p 140 [(.read,streamPtr a + 112,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run140,at140⟩ := op140
  rw [obs140] at run140
  let s140 := regStep l.actualEntry 140 s 6 (f)
  have pc144 : At (a := a) l s140 144 := at140
  have mem140 : bytes a s140 = bytes a s := bytes_mem_congr (s := s140) (t := s) rfl
  have w140_2 : HasWord s140 2 (frame p) := regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have w140_5 : HasWord s140 5 (streamPtr a) := regStep_keeps base (by decide) (by decide) (by decide)
  have w140_6 : HasWord s140 6 (f) := word_set (by decide) _
  have op144 := readStream (dst := 7) e pc144 (by decide) (by decide) w140_5
    (show View p (arena a s140) m by unfold arena;rw [mem140];exact view) 96 (by decide) (by decide) (by rfl) (by rfl)
  have obs144 : observe (address l.actualEntry 144) 144 s140 = event p 144 [(.read,streamPtr a + 96,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s140.regs.get? .x5 = some (streamPtr a) := w140_5
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run144,at144⟩ := op144
  rw [obs144] at run144
  let s144 := regStep l.actualEntry 144 s140 7 (written)
  have pc148 : At (a := a) l s144 148 := at144
  have mem144 : bytes a s144 = bytes a s := bytes_mem_congr (s := s144) (t := s) rfl
  have w144_2 : HasWord s144 2 (frame p) := regStep_keeps w140_2 (by decide) (by decide) (by decide)
  have w144_5 : HasWord s144 5 (streamPtr a) := regStep_keeps w140_5 (by decide) (by decide) (by decide)
  have w144_6 : HasWord s144 6 (f) := regStep_keeps w140_6 (by decide) (by decide) (by decide)
  have w144_7 : HasWord s144 7 (written) := word_set (by decide) _
  have run := steps_append run140 (run144)
  have step := one_less (lhs := 6) (rhs := 7) (target := 164) e pc148 (by decide)
    16 f written (by decide) (by decide) w144_6 w144_7 (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 148) 148 s144 = event p 148 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [obs,count] at step
  by_cases z : (frontier (streamKey a) m).toNat < readLE m (writtenField (streamKey a)) 8
  · unfold f at step
    rw [if_pos z,if_pos z] at step
    rw [if_pos z]
    let t := jumpStep l.actualEntry 148 s144 (address l.actualEntry 164)
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e (steps_append run step.1)) safe,locateAt e step.2,
      ctl.same step.2.frame (jump_keeps w144_2 (by decide) (by decide)) mt,mt,
      jump_keeps w144_5 (by decide) (by decide)⟩
  · unfold f at step
    rw [if_neg z,if_neg z] at step
    rw [if_neg z]
    let t := skipStep l.actualEntry 148 s144
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e (steps_append run step.1)) safe,locateAt e step.2,
      ctl.same step.2.frame (skip_keeps w144_2 (by decide) (by decide)) mt,mt,
      skip_keeps w144_5 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64

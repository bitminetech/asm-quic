import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Measure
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

def compareTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 98]

theorem compareTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ compareTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [compareTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 98 (by decide)
    simp

theorem checkBoundary (e : Loaded l a) (ctl : Control a s) (pc : Located a s 98)
    {base off state ptr total ack : Address}
    (h0 : HasWord s 5 base)
    (h1 : HasWord s 6 off)
    (h2 : HasWord s 10 state)
    (h3 : HasWord s 7 ptr)
    (h4 : HasWord s 12 total)
    (h5 : HasWord s 13 ack) :
    ∃ t, Segment a d (compareTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if ack.toNat < total.toNat then 132 else 102) ∧ Control a t ∧
      bytes a t = bytes a s ∧
      HasWord t 5 base ∧ HasWord t 6 off ∧ HasWord t 10 state ∧ HasWord t 7 ptr ∧ HasWord t 12 total := by
  let p := buffers a
  have safe := compareTraceSafe e.geometry (tableFit a)
  have step := one_less (lhs := 13) (rhs := 12) (target := 132) e (locate e ctl pc) (by decide)
    34 ack total (by decide) (by decide) h5 h4 (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 98) 98 s = event p 98 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [obs] at step
  by_cases cmp : ack.toNat < total.toNat
  · rw [if_pos cmp,if_pos cmp] at step
    rw [if_pos cmp]
    let t := jumpStep l.actualEntry 98 s (address l.actualEntry 132)
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e step.1) safe,locateAt e step.2,
      ctl.same step.2.frame (jump_keeps ctl.sp (by decide) (by decide)) mt,mt,
      jump_keeps h0 (by decide) (by decide),
      jump_keeps h1 (by decide) (by decide),
      jump_keeps h2 (by decide) (by decide),
      jump_keeps h3 (by decide) (by decide),
      jump_keeps h4 (by decide) (by decide)⟩
  · rw [if_neg cmp,if_neg cmp] at step
    rw [if_neg cmp]
    let t := skipStep l.actualEntry 98 s
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e step.1) safe,locateAt e step.2,
      ctl.same step.2.frame (skip_keeps ctl.sp (by decide) (by decide)) mt,mt,
      skip_keeps h0 (by decide) (by decide),
      skip_keeps h1 (by decide) (by decide),
      skip_keeps h2 (by decide) (by decide),
      skip_keeps h3 (by decide) (by decide),
      skip_keeps h4 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64

import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Enter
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

def backTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 66]

theorem backTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ backTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [backTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 66 (by decide)
    simp

theorem back (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (pc : s.regs.get? .PC = some (Remove.returnPC d)) (scratch : Scratch s) :
    ∃ t, Segment a d (backTrace (buffers a) (streamKey a)) s t ∧
      Located a t 14 ∧ Control a t ∧ Scratch t ∧ bytes a t = bytes a s := by
  let p := buffers a
  have here : Located a s 66 := by rw [(removalAddress e srv).2] at pc;exact pc
  have safe := backTraceSafe e.geometry (tableFit a)
  let t := jumpStep l.actualEntry 66 s (address l.actualEntry 14)
  have step := one_jal (dest := 14) e (locate e ctl here) (by decide) (-52) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 66) 66 s = event p 66 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  rw [obs] at step
  have same : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
  exact ⟨t,Segment.straight (rawPath e step.1) safe,locateAt e step.2,
    ctl.same step.2.frame (jump_keeps ctl.sp (by decide) (by decide)) same,scratch.jumpStep,same⟩

end Quic.StreamAdvance.RISCV64

import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64LinkRead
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

def lastTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 114]

theorem lastTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ lastTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [lastTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 114 (by decide)
    simp

theorem testLast (e : Loaded l a) (ctl : Control a s) (pc : Located a s 114)
    {off : Nat} (h : Held a s off) {v : Address}
    (word : HasWord s 7 v) :
    ∃ t, Segment a d (lastTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if v = 0 then 118 else 122) ∧ Control a t ∧
      bytes a t = bytes a s ∧ Held a t off := by
  let p := buffers a
  have safe := lastTraceSafe e.geometry (tableFit a)
  have step := one_branch (lhs := 7) (rhs := 0) (target := 122) e (locate e ctl pc) (by decide)
    .ne 8 v 0 (by decide) (by decide) word (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 114) 114 s = event p 114 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs] at step
  by_cases z : v = 0
  · have cond : ¬ v ≠ 0 := fun ne => ne z
    rw [if_neg cond,if_neg cond] at step
    rw [if_pos z]
    let t := skipStep l.actualEntry 114 s
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e step.1) safe,locateAt e step.2,
      ctl.same step.2.frame (skip_keeps ctl.sp (by decide) (by decide)) mt,mt,
      ⟨skip_keeps h.base (by decide) (by decide),
       skip_keeps h.offset (by decide) (by decide),
       skip_keeps h.state (by decide) (by decide)⟩⟩
  · have cond : v ≠ 0 := z
    rw [if_pos cond,if_pos cond] at step
    rw [if_neg z]
    let t := jumpStep l.actualEntry 114 s (address l.actualEntry 122)
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e step.1) safe,locateAt e step.2,
      ctl.same step.2.frame (jump_keeps ctl.sp (by decide) (by decide)) mt,mt,
      ⟨jump_keeps h.base (by decide) (by decide),
       jump_keeps h.offset (by decide) (by decide),
       jump_keeps h.state (by decide) (by decide)⟩⟩

end Quic.StreamAdvance.RISCV64

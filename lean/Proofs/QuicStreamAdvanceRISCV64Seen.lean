import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64FinOp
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

def seenTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 132 [(.read,streamAddress p k + 200,8)],
   event p 136]

theorem seenTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ seenTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [seenTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 132 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 8 (by decide) (by decide))
  · apply siteBound g 136 (by decide)
    simp

theorem seen (e : Loaded l a) (ctl : Control a s) (pc : Located a s 132)
    (view : View (buffers a) (arena a s) m) (base : HasWord s 5 (streamPtr a)) :
    ∃ t, Segment a d (seenTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if finSeen (streamKey a) m = true then 140 else 164) ∧
      Control a t ∧ bytes a t = bytes a s ∧ HasWord t 5 (streamPtr a) := by
  let p := buffers a
  let k := streamKey a
  have safe := seenTraceSafe e.geometry (tableFit a)
  have op132 := readStream (dst := 6) e (locate e ctl pc) (by decide) (by decide) base
    view 200 (by decide) (by decide) (by rfl) (by rfl)
  have obs132 : observe (address l.actualEntry 132) 132 s = event p 132 [(.read,streamPtr a + 200,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run132,at132⟩ := op132
  rw [obs132] at run132
  let s132 := regStep l.actualEntry 132 s 6 (readWord m (ranges k))
  have pc136 : At (a := a) l s132 136 := at132
  have mem132 : bytes a s132 = bytes a s := bytes_mem_congr (s := s132) (t := s) rfl
  have w132_2 : HasWord s132 2 (frame p) := regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have w132_5 : HasWord s132 5 (streamPtr a) := regStep_keeps base (by decide) (by decide) (by decide)
  have w132_6 : HasWord s132 6 (readWord m (ranges k)) := word_set (by decide) _
  have run := run132
  let val := readWord m (ranges k)
  have step := one_signed_ge (lhs := 6) (rhs := 0) (target := 164) e pc136 (by decide)
    28 val 0 (by decide) (by decide) w132_6 (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 136) 136 s132 = event p 136 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [obs] at step
  have cmp : (0 : Address).toInt ≤ val.toInt ↔ ¬ finSeen (streamKey a) m = true := by
    rw [show (0 : Address).toInt = 0 by decide,← Int.not_lt,sign_flag];rfl
  by_cases z : finSeen (streamKey a) m = true
  · have cond : ¬ (0 : Address).toInt ≤ val.toInt := fun h => cmp.mp h z
    rw [if_neg cond,if_neg cond] at step
    rw [if_pos z]
    let t := skipStep l.actualEntry 136 s132
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e (steps_append run step.1)) safe,locateAt e step.2,
      ctl.same step.2.frame (skip_keeps w132_2 (by decide) (by decide)) mt,mt,
      skip_keeps w132_5 (by decide) (by decide)⟩
  · have cond : (0 : Address).toInt ≤ val.toInt := cmp.mpr z
    rw [if_pos cond,if_pos cond] at step
    rw [if_neg z]
    let t := jumpStep l.actualEntry 136 s132 (address l.actualEntry 164)
    have mt : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    exact ⟨t,Segment.straight (rawPath e (steps_append run step.1)) safe,locateAt e step.2,
      ctl.same step.2.frame (jump_keeps w132_2 (by decide) (by decide)) mt,mt,
      jump_keeps w132_5 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64

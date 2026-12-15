import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Gap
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

def selectTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 40]

theorem selectTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ selectTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 40 (by decide)
    simp

def moveTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 40,
   event p 44]

theorem moveTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ moveTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [moveTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 40 (by decide)
    simp
  · apply siteBound g 44 (by decide)
    simp

def chooseTrace (p : Buffers) (k : Nat) (f stop : Address) :=
  if stop.toNat ≤ f.toNat then selectTrace p k else moveTrace p k

theorem selectEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 40)
    (scratch : Scratch s) (base : HasWord s 5 (streamPtr a))
    {f stop : Address} (last : HasWord s 12 stop) (ack : HasWord s 13 f) :
    ∃ t, Segment a d (chooseTrace (buffers a) (streamKey a) f stop) s t ∧
      Located a t 46 ∧ Control a t ∧ Scratch t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (streamPtr a) ∧ HasWord t 13 (if f ≤ stop then stop else f) := by
  let p := buffers a
  have step := one_branch (lhs := 13) (rhs := 12) (target := 46) e (locate e ctl pc) (by decide)
    .ge 6 f stop (by decide) (by decide) ack last (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 40) 40 s = event p 40 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs] at step
  unfold chooseTrace
  by_cases more : stop.toNat ≤ f.toNat
  · rw [if_pos more,if_pos more] at step
    have eq : (if f ≤ stop then stop else f) = f := by split <;> bv_omega
    rw [if_pos more,eq]
    let u := jumpStep l.actualEntry 40 s (address l.actualEntry 46)
    have same : bytes a u = bytes a s := bytes_mem_congr (s := u) (t := s) rfl
    exact ⟨u,Segment.straight (rawPath e step.1) (selectTraceSafe e.geometry (tableFit a)),
      locateAt e step.2,ctl.same step.2.frame (jump_keeps ctl.sp (by decide) (by decide)) same,
      scratch.jumpStep,same,jump_keeps base (by decide) (by decide),jump_keeps ack (by decide) (by decide)⟩
  · rw [if_neg more,if_neg more] at step
    rw [if_neg more,if_pos (show f ≤ stop by bv_omega)]
    let u := skipStep l.actualEntry 40 s
    have pc44 : At (a := a) l u 44 := step.2
    have src : HasWord u 12 stop := skip_keeps last (by decide) (by decide)
    have mv := one_add (lhs := 0) (rhs := 12) (dst := 13) e pc44 (by decide) (by decide)
      (by decide) (by decide) 0 stop (by rfl) src (by rfl)
    have obs44 : observe (address l.actualEntry 44) 44 u = event p 44 := by
      unfold event;rw [show p.entry = _ from buffer_entry e];rfl
    simp only [obs44] at mv
    rw [show (0 : Address) + stop = stop by bv_omega] at mv
    let t := regStep l.actualEntry 44 u 13 stop
    have atEnd : At (a := a) l t 46 := mv.2
    have same : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
    have sp : HasWord u 2 (frame p) := skip_keeps ctl.sp (by decide) (by decide)
    have ptr : HasWord u 5 (streamPtr a) := skip_keeps base (by decide) (by decide)
    exact ⟨t,Segment.straight (rawPath e (steps_append step.1 mv.1)) (moveTraceSafe e.geometry (tableFit a)),
      locateAt e atEnd,ctl.same atEnd.frame (regStep_keeps sp (by decide) (by decide) (by decide)) same,
      scratch.skipStep.regStep,same,regStep_keeps ptr (by decide) (by decide) (by decide),word_set (by decide) _⟩

end Quic.StreamAdvance.RISCV64

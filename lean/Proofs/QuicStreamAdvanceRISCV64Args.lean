import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Dispatch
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

def argTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 50,
   event p 54]

theorem argTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ argTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [argTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 50 (by decide)
    simp
  · apply siteBound g 54 (by decide)
    simp

theorem prepareRegs (e : Loaded l a) (ctl : Control a s) (pc : Located a s 50)
    (scratch : Scratch s) (base : HasWord s 5 (streamPtr a)) :
    ∃ t, Segment a d (argTrace (buffers a) (streamKey a)) s t ∧
      Located a t 56 ∧ Control a t ∧ Scratch t ∧ bytes a t = bytes a s ∧
      HasWord t 10 (listAddress a) ∧ HasWord t 11 6 := by
  let p := buffers a
  have add : streamPtr a + sign_extend (m := 64) (200#12) = listAddress a := by
    rw [list_address]; exact field _ _ 200
  have left := one_addi (src := 5) (dst := 10) e (locate e ctl pc) (by decide) (by decide)
    (by decide) _ base (200#12) (by rfl)
  have ev : observe (address l.actualEntry 50) 50 s = event p 50 := by
    unfold event; rw [show p.entry = _ from buffer_entry e];rfl
  rw [add,ev] at left
  let u := regStep l.actualEntry 50 s 10 (listAddress a)
  have pc54 : At (a := a) l u 54 := left.2
  have right := one_addi (src := 0) (dst := 11) e pc54 (by decide) (by decide)
    (by decide) 0 (by rfl) (6#12) (by rfl)
  have ev' : observe (address l.actualEntry 54) 54 u = event p 54 := by
    unfold event; rw [show p.entry = _ from buffer_entry e];rfl
  rw [show (0 : Address) + sign_extend (m := 64) (6#12) = 6 by decide +kernel,ev'] at right
  let t := regStep l.actualEntry 54 u 11 6
  have fin : At (a := a) l t 56 := right.2
  have sp : HasWord u 2 (frame p) := regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have arg : HasWord u 10 (listAddress a) := word_set (by decide) _
  have mem : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
  exact ⟨t,Segment.straight (rawPath e (steps_append left.1 right.1)) (argTraceSafe e.geometry (tableFit a)),
    locateAt e fin,ctl.same fin.frame (regStep_keeps sp (by decide) (by decide) (by decide)) mem,
    scratch.regStep.regStep,mem,regStep_keeps arg (by decide) (by decide) (by decide),word_set (by decide) _⟩

end Quic.StreamAdvance.RISCV64

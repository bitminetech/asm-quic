import Proofs.QuicDetectLossRISCV64AckRead
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def checkTrace (p : Buffers) := [event p 72,event p 74]

theorem ack_check (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : AckState a s 72) :
    ∃ t, Steps (buffers a).entry (checkTrace (buffers a)) s t ∧
      AckState a t (if a.input.x.largestAcked = none then 480 else 78) := by
  let p := buffers a
  have pc : At (a := a) l s 72 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 5) e pc (by decide) (by decide) (by decide) 0 rfl (-1) rfl
  let u := regStep l.actualEntry 72 s 5 (-1)
  have cu : At (a := a) l u 74 := li.2
  have num : HasWord u 23 (largest a) := regStep_keeps h.number (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 23) (rhs := 5) (target := 480) e cu (by decide)
    .eq 406 (largest a) (-1) (by decide) (by decide) num (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  have flag : largest a = -1 ↔ a.input.x.largestAcked = none := a.input.no_ack valid
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq,flag] at br
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have base : HasWord u 25 p.state := regStep_keeps h.base (by decide) (by decide) (by decide)
  have idx : HasWord u 18 (space a) := regStep_keeps h.index (by decide) (by decide) (by decide)
  have conn : HasWord u 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have ptr : HasWord u 19 (spacePtr a) := regStep_keeps h.ptr (by decide) (by decide) (by decide)
  by_cases absent : a.input.x.largestAcked = none
  · rw [if_pos absent,if_pos absent] at br
    rw [if_pos absent]
    refine ⟨_,?_,⟨jump_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact br.2.pc,jump_keeps base (by decide) (by decide),
      jump_keeps idx (by decide) (by decide),jump_keeps conn (by decide) (by decide),
      h.scratch.regStep.jumpStep,jump_keeps ptr (by decide) (by decide),h.view,
      jump_keeps num (by decide) (by decide)⟩
    unfold checkTrace event
    rw [buffer_entry e]
    exact li.1.append br.1
  · rw [if_neg absent,if_neg absent] at br
    rw [if_neg absent]
    refine ⟨_,?_,⟨skip_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [buffer_entry e];exact br.2.pc,skip_keeps base (by decide) (by decide),
      skip_keeps idx (by decide) (by decide),skip_keeps conn (by decide) (by decide),
      h.scratch.regStep.skipStep,skip_keeps ptr (by decide) (by decide),h.view,
      skip_keeps num (by decide) (by decide)⟩
    unfold checkTrace event
    rw [buffer_entry e]
    exact li.1.append br.1

end Quic.DetectLoss.Machine.RISCV64

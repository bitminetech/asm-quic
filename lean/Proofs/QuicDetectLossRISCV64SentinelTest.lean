import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64GapTest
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

def sentinelTestTrace (p : Buffers) := [event p 278,event p 280]

theorem sentinelTest_run (e : Loaded l a) (h : Visiting a s i item 278)
    (info : HasWord s 5 (infoW a.input item)) (pn : HasWord s 6 (packetNumberW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (sentinelTestTrace (buffers a)) s t ∧
      Visiting a t i item (if cutoffW a.input.x = unset then 288 else 284) ∧
      HasWord t 5 (infoW a.input item) ∧
      HasWord t 6 (packetNumberW a.input item) ∧
      HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 278 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 29) e pc (by decide) (by decide) (by decide) 0 rfl (-1) rfl
  let u := regStep l.actualEntry 278 s 29 unset
  have cu : At (a := a) l u 280 := li.2
  have br := one_branch (lhs := 21) (rhs := 29) (target := 288) e cu (by decide)
    .eq 8 (cutoffW a.input.x) unset (by decide) (by decide)
    (regStep_keeps h.cutoff (by decide) (by decide) (by decide)) (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq] at br
  unfold sentinelTestTrace event
  rw [buffer_entry e]
  by_cases test : cutoffW a.input.x = unset
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,li.1.append br.1,
      ⟨⟨jump_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.jumpStep,
    jump_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (pn) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,li.1.append br.1,
      ⟨⟨skip_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.skipStep,
    skip_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (pn) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

import Proofs.QuicDetectLossDeadlineRule
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Decision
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

def dueTrace (p : Buffers) := [event p 288,event p 292]

theorem due_run (e : Loaded l a) (h : Visiting a s i item 288)
    (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (dueTrace (buffers a)) s t ∧
      Visiting a t i item (if (candidateW a.input item).toNat < (packetTimeW a.input item).toNat then 196 else 296) ∧
      HasWord t 28 (candidateW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 288 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have add := one_add (lhs := 7) (rhs := 20) (dst := 28) e pc (by decide) (by decide) (by decide)
    (by decide) (packetTimeW a.input item) (delayW a.input.x) time h.delay rfl
  let u := regStep l.actualEntry 288 s 28 (candidateW a.input item)
  have cu : At (a := a) l u 292 := add.2
  have val : HasWord u 28 (candidateW a.input item) := word_set (by decide) _
  have br := one_bltu (lhs := 28) (rhs := 7) (target := 196) e cu (by decide)
    (-96) (candidateW a.input item) (packetTimeW a.input item) (by decide) (by decide)
    val (regStep_keeps time (by decide) (by decide) (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  unfold dueTrace event
  rw [buffer_entry e]
  by_cases test : (candidateW a.input item).toNat < (packetTimeW a.input item).toNat
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,add.1.append br.1,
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
      jump_keeps (val) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,add.1.append br.1,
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
      skip_keeps (val) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

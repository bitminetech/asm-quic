import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Selection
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

def gapTestTrace (p : Buffers) := [event p 268,event p 272,event p 274]

theorem gapTest_run (e : Loaded l a) (h : Visiting a s i item 268)
    (info : HasWord s 5 (infoW a.input item)) (pn : HasWord s 6 (packetNumberW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (gapTestTrace (buffers a)) s t ∧
      Visiting a t i item (if 3 ≤ (largest a - packetNumberW a.input item).toNat then 310 else 278) ∧
      HasWord t 5 (infoW a.input item) ∧
      HasWord t 6 (packetNumberW a.input item) ∧
      HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 268 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let diff := largest a - packetNumberW a.input item
  have sub := one_sub (lhs := 23) (rhs := 6) (dst := 28) e pc (by decide) (by decide) (by decide)
    (by decide) (largest a) (packetNumberW a.input item) h.number pn rfl
  let u := regStep l.actualEntry 268 s 28 diff
  have cu : At (a := a) l u 272 := sub.2
  have li := one_addi (src := 0) (dst := 29) e cu (by decide) (by decide) (by decide) 0 rfl 3 rfl
  let v := regStep l.actualEntry 272 u 29 3
  have cv : At (a := a) l v 274 := li.2
  have val : HasWord u 28 diff := word_set (by decide) _
  have br := one_branch (lhs := 28) (rhs := 29) (target := 310) e cv (by decide)
    .ge 36 diff 3 (by decide) (by decide)
    (regStep_keeps val (by decide) (by decide) (by decide)) (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq,show (3 : Address).toNat = 3 by rfl,diff] at br
  unfold gapTestTrace event
  rw [buffer_entry e]
  by_cases test : 3 ≤ (largest a - packetNumberW a.input item).toNat
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,sub.1.append (li.1.append br.1),
      ⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (pn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,sub.1.append (li.1.append br.1),
      ⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (pn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

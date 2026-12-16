import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SpanDiff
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

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def compareSpanTrace (p : Buffers) := [event p 416 [(.read,frame p+176,8)],event p 418]

theorem compareSpan_run (e : Loaded l a) {st : SpanSweep}
    (h : Tracking a s i item 416 (rows,some st)) (diff : HasWord s 7 (widthW st)) :
    ∃ t, Steps (buffers a).entry (compareSpanTrace (buffers a)) s t ∧
      Tracking a t i item (if (widthW st).toNat ≤ (bestW (some st)).toNat then 424 else 422) (rows,some st) ∧
      HasWord t 7 (widthW st) := by
  let p := buffers a
  have pc : At (a := a) l s 416 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have rd := one_load8 (src := 2) (dst := 6) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 176 rfl (slot p 176) rfl (stackScope e 176 (by decide) (by decide)).1
  have val : mappedBytes (mapping a s) (slot p 176) 8 = bestW (some st) :=
    (mappedWord (v := slot p 176) (stackFit e.geometry (d := 176) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.span
  dsimp only at rd
  rw [val] at rd
  let t := regStep l.actualEntry 416 s 6 (bestW (some st))
  have ct : At (a := a) l t 418 := rd.2
  have br := one_branch (lhs := 6) (rhs := 7) (target := 424) e ct (by decide)
    .ge 6 (bestW (some st)) (widthW st) (by decide) (by decide) (word_set (by decide) _)
    (regStep_keeps diff (by decide) (by decide) (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  unfold compareSpanTrace event
  rw [buffer_entry e]
  by_cases test : (widthW st).toNat ≤ (bestW (some st)).toNat
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    refine ⟨_,?_,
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
      jump_keeps (regStep_keeps (diff) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    refine ⟨_,?_,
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
      skip_keeps (regStep_keeps (diff) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1

end Quic.DetectLoss.Machine.RISCV64

import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ReadPrevious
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

def emptySpanTrace (p : Buffers) := [event p 392]

theorem emptySpan_run (e : Loaded l a) (h : Tracking a s i item 392 q)
    (time : HasWord s 7 (packetTimeW a.input item)) (ack : HasWord s 28 (bar)) (word : HasWord s 5 (earliestW q.2)) :
    ∃ t, Steps (buffers a).entry (emptySpanTrace (buffers a)) s t ∧
      Tracking a t i item (if earliestW q.2 = 0 then 406 else 396) q ∧
      HasWord t 7 (packetTimeW a.input item) ∧ HasWord t 28 (bar) ∧ HasWord t 5 (earliestW q.2) := by
  let p := buffers a
  have pc : At (a := a) l s 392 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 5) (rhs := 0) (target := 406) e pc (by decide)
    .eq 14 (earliestW q.2) 0 (by decide) (by decide)
    word rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq] at br
  unfold emptySpanTrace event
  rw [buffer_entry e]
  by_cases test : earliestW q.2 = 0
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,br.1,
      ⟨⟨jump_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (h.base) (by decide) (by decide),
    jump_keeps (h.index) (by decide) (by decide),
    jump_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.jumpStep,
    jump_keeps (h.ptr) (by decide) (by decide),
    jump_keeps (h.number) (by decide) (by decide),
    jump_keeps (h.delay) (by decide) (by decide),
    jump_keeps (h.cutoff) (by decide) (by decide),
    jump_keeps (h.latest) (by decide) (by decide),
    jump_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (h.record) (by decide) (by decide)⟩,
      jump_keeps (time) (by decide) (by decide),
      jump_keeps (ack) (by decide) (by decide),
      jump_keeps (word) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,br.1,
      ⟨⟨skip_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (h.base) (by decide) (by decide),
    skip_keeps (h.index) (by decide) (by decide),
    skip_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.skipStep,
    skip_keeps (h.ptr) (by decide) (by decide),
    skip_keeps (h.number) (by decide) (by decide),
    skip_keeps (h.delay) (by decide) (by decide),
    skip_keeps (h.cutoff) (by decide) (by decide),
    skip_keeps (h.latest) (by decide) (by decide),
    skip_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (h.record) (by decide) (by decide)⟩,
      skip_keeps (time) (by decide) (by decide),
      skip_keeps (ack) (by decide) (by decide),
      skip_keeps (word) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

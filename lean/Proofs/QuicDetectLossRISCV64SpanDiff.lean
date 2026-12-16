import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64WriteBest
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

def spanDiffTrace (p : Buffers) := [event p 412]

def widthW (st : SpanSweep) := lastW (some st) - earliestW (some st)

theorem spanDiff_run (e : Loaded l a) {st : SpanSweep}
    (h : Tracking a s i item 412 (rows,some st))
    (first : HasWord s 5 (earliestW (some st))) (time : HasWord s 7 (lastW (some st))) :
    ∃ t, Steps (buffers a).entry (spanDiffTrace (buffers a)) s t ∧
      Tracking a t i item 416 (rows,some st) ∧ HasWord t 7 (widthW st) := by
  let p := buffers a
  have pc : At (a := a) l s 412 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have sub := one_sub (lhs := 7) (rhs := 5) (dst := 7) e pc (by decide) (by decide) (by decide)
    (by decide) (lastW (some st)) (earliestW (some st)) time first rfl
  unfold spanDiffTrace event
  rw [buffer_entry e]
  exact ⟨_,sub.1,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),sub.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact sub.2.pc,h.atSlot,h.progress,
    regStep_keeps (h.base) (by decide) (by decide) (by decide),
    regStep_keeps (h.index) (by decide) (by decide) (by decide),
    regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
    h.scratch.regStep,
    regStep_keeps (h.ptr) (by decide) (by decide) (by decide),
    regStep_keeps (h.number) (by decide) (by decide) (by decide),
    regStep_keeps (h.delay) (by decide) (by decide) (by decide),
    regStep_keeps (h.cutoff) (by decide) (by decide) (by decide),
    regStep_keeps (h.latest) (by decide) (by decide) (by decide),
    regStep_keeps (h.cursor) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (h.record) (by decide) (by decide) (by decide)⟩,
    word_set (by decide) _⟩

end Quic.DetectLoss.Machine.RISCV64

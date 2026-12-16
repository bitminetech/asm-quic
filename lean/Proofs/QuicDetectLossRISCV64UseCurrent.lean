import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SameEndpoint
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

def useCurrentTrace (p : Buffers) := [event p 406]

theorem useCurrent_run (e : Loaded l a) (h : Tracking a s i item 406 q)
    (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (useCurrentTrace (buffers a)) s t ∧
      Tracking a t i item 408 q ∧ HasWord t 7 (packetTimeW a.input item) ∧
      HasWord t 5 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 406 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have mv := move_reg (src := 7) (dst := 5) e pc (by decide) (by decide) (by decide)
    (packetTimeW a.input item) time rfl
  unfold useCurrentTrace event
  rw [buffer_entry e]
  exact ⟨_,mv.1,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),mv.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact mv.2.pc,h.atSlot,h.progress,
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
    regStep_keeps time (by decide) (by decide) (by decide),word_set (by decide) _⟩

end Quic.DetectLoss.Machine.RISCV64

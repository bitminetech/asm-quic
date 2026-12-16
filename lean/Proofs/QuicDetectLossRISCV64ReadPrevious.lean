import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ReadEarliest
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

def readPreviousTrace (p : Buffers) := [event p 400 [(.read,frame p+168,8)]]

theorem readPrevious_run (e : Loaded l a) (h : Tracking a s i item 400 q)
    (time : HasWord s 7 (packetTimeW a.input item)) (ack : HasWord s 28 (bar)) :
    ∃ t, Steps (buffers a).entry (readPreviousTrace (buffers a)) s t ∧
      Tracking a t i item 402 q ∧ HasWord t 7 (packetTimeW a.input item) ∧
      HasWord t 28 (bar) ∧ HasWord t 5 (lastW q.2) := by
  let p := buffers a
  have pc : At (a := a) l s 400 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have rd := one_load8 (src := 2) (dst := 5) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 168 rfl (slot p 168) rfl (stackScope e 168 (by decide) (by decide)).1
  have val : mappedBytes (mapping a s) (slot p 168) 8 = lastW q.2 :=
    (mappedWord (v := slot p 168) (stackFit e.geometry (d := 168) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.last
  dsimp only at rd
  rw [val] at rd
  let t := regStep l.actualEntry 400 s 5 (lastW q.2)
  have ct : At (a := a) l t 402 := rd.2
  refine ⟨t,?_,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress,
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
    regStep_keeps (time) (by decide) (by decide) (by decide),
      regStep_keeps (ack) (by decide) (by decide) (by decide),word_set (by decide) _⟩
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  simpa only [readPreviousTrace,event,buffer_entry e,observe,reg,x,Option.getD_some] using rd.1

end Quic.DetectLoss.Machine.RISCV64

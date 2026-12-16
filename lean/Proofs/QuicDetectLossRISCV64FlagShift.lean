import Proofs.QuicDetectLossPacketFlags
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64LiveSlot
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

def flagShiftTrace (p : Buffers) := [event p 310]

theorem flagShift_run (e : Loaded l a) (h : Visiting a s i item 310)
    (info : HasWord s 5 (infoW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (flagShiftTrace (buffers a)) s t ∧
      Visiting a t i item 314 ∧ HasWord t 28 (flagsW a.input item) ∧
      HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 310 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have sh := one_srli (src := 5) (dst := 28) e pc (by decide) (by decide) (by decide)
    (infoW a.input item) info 24 rfl
  let t := regStep l.actualEntry 310 s 28 (flagsW a.input item)
  have ct : At (a := a) l t 314 := sh.2
  unfold flagShiftTrace event
  rw [buffer_entry e]
  exact ⟨t,sh.1,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress,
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
    word_set (by decide) _,regStep_keeps time (by decide) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

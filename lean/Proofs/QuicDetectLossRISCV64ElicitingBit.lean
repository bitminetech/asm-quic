import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64FlightBit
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

def elicitingBitTrace (p : Buffers) := [event p 328,event p 332]

theorem elicitingBit_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Tracking a s i item 328 q)
    (bits : HasWord s 28 (flagsW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (elicitingBitTrace (buffers a)) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 424 else 336) q ∧
      HasWord t 28 (flagsW a.input item) ∧ HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have bit := (a.input.packetFlags valid h.atSlot live).2
  have zero : flagsW a.input item &&& 2 = 0 ↔ pkt.ackEliciting = false := by
    rw [← bit];simp [bne]
  have pc : At (a := a) l s 328 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have mask := one_andi (src := 28) (dst := 29) e pc (by decide) (by decide) (by decide)
    (flagsW a.input item) bits 2 rfl
  let u := regStep l.actualEntry 328 s 29 (flagsW a.input item &&& 2)
  have cu : At (a := a) l u 332 := mask.2
  have br := one_branch (lhs := 29) (rhs := 0) (target := 424) e cu (by decide)
    .eq 92 (flagsW a.input item &&& 2) 0 (by decide) (by decide)
    (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq,zero] at br
  unfold elicitingBitTrace event
  rw [buffer_entry e]
  by_cases test : pkt.ackEliciting = false
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,mask.1.append br.1,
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
      jump_keeps (regStep_keeps (bits) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,mask.1.append br.1,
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
      skip_keeps (regStep_keeps (bits) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

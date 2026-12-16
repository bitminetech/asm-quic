import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ElicitingBit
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

def updateLatestTrace (p : Buffers) (sent old : Address) :=
  [event p 322] ++ if sent.toNat ≤ old.toNat then [] else [event p 326]

theorem updateLatest_run (e : Loaded l a) (h : Visiting a s i item 322)
    (bits : HasWord s 28 (flagsW a.input item)) (time : HasWord s 7 (packetTimeW a.input item))
    (result : latestLossW a.input.x (i+1) = wordMaximum (packetTimeW a.input item) (latestLossW a.input.x i)) :
    ∃ t, Steps (buffers a).entry (updateLatestTrace (buffers a) (packetTimeW a.input item) (latestLossW a.input.x i)) s t ∧
      Tracking a t i item 328 (prefixCursor a.input.x i) ∧
      HasWord t 28 (flagsW a.input item) ∧ HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 322 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 24) (rhs := 7) (target := 328) e pc (by decide)
    .ge 6 (latestLossW a.input.x i) (packetTimeW a.input item) (by decide) (by decide)
    h.latest time rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  unfold updateLatestTrace event
  rw [buffer_entry e]
  by_cases earlier : (packetTimeW a.input item).toNat ≤ (latestLossW a.input.x i).toNat
  · rw [if_pos earlier,if_pos earlier] at br
    rw [if_pos earlier,List.append_nil]
    have eq := result.trans (if_neg (Nat.not_lt.mpr earlier))
    exact ⟨_,br.1,⟨⟨jump_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (h.base) (by decide) (by decide),
    jump_keeps (h.index) (by decide) (by decide),
    jump_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.jumpStep,
    jump_keeps (h.ptr) (by decide) (by decide),
    jump_keeps (h.number) (by decide) (by decide),
    jump_keeps (h.delay) (by decide) (by decide),
    jump_keeps (h.cutoff) (by decide) (by decide),
    by rw [eq];exact jump_keeps (h.latest) (by decide) (by decide),
    jump_keeps (h.cursor) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (h.record) (by decide) (by decide)⟩,
      jump_keeps (bits) (by decide) (by decide),
      jump_keeps (time) (by decide) (by decide)⟩
  rw [if_neg earlier,if_neg earlier] at br
  rw [if_neg earlier]
  have eq := result.trans (if_pos (Nat.lt_of_not_ge earlier))
  have mv := move_reg (src := 7) (dst := 24) e br.2 (by decide) (by decide) (by decide)
    (packetTimeW a.input item) (skip_keeps time (by decide) (by decide)) rfl
  exact ⟨_,br.1.append mv.1,⟨⟨regStep_keeps (skip_keeps (h.sp) (by decide) (by decide)) (by decide) (by decide) (by decide),mv.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact mv.2.pc,h.atSlot,h.progress,
    regStep_keeps (skip_keeps (h.base) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.index) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.skipStep.regStep,
    regStep_keeps (skip_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.number) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.delay) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.cutoff) (by decide) (by decide)) (by decide) (by decide) (by decide),
    by rw [eq];exact word_set (by decide) _,
    regStep_keeps (skip_keeps (h.cursor) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (skip_keeps (h.record) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
      regStep_keeps (skip_keeps (bits) (by decide) (by decide)) (by decide) (by decide) (by decide),
      regStep_keeps (skip_keeps (time) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

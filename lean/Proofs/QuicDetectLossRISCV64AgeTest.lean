import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SentinelTest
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

def ageTestTrace (p : Buffers) := [event p 284]

theorem ageTest_run (e : Loaded l a) (h : Visiting a s i item 284)
    (info : HasWord s 5 (infoW a.input item)) (pn : HasWord s 6 (packetNumberW a.input item)) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (ageTestTrace (buffers a)) s t ∧
      Visiting a t i item (if (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat then 310 else 288) ∧
      HasWord t 5 (infoW a.input item) ∧
      HasWord t 6 (packetNumberW a.input item) ∧
      HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have pc : At (a := a) l s 284 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 21) (rhs := 7) (target := 310) e pc (by decide)
    .ge 26 (cutoffW a.input.x) (packetTimeW a.input item) (by decide) (by decide)
    h.cutoff time rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  unfold ageTestTrace event
  rw [buffer_entry e]
  by_cases test : (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat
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
      jump_keeps (info) (by decide) (by decide),
      jump_keeps (pn) (by decide) (by decide),
      jump_keeps (time) (by decide) (by decide)⟩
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
      skip_keeps (info) (by decide) (by decide),
      skip_keeps (pn) (by decide) (by decide),
      skip_keeps (time) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

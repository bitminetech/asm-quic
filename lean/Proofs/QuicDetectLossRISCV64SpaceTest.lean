import Proofs.QuicDetectLossEligibility
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64DeadSlot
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

def spaceTestTrace (p : Buffers) := [event p 244,event p 248,event p 252]

theorem spaceTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Visiting a s i item 244) (info : HasWord s 5 (infoW a.input item)) :
    ∃ t, Steps (buffers a).entry (spaceTestTrace (buffers a)) s t ∧
      Visiting a t i item (if pkt.space ≠ a.input.x.space then 196 else 256) ∧ HasWord t 5 (infoW a.input item) := by
  let p := buffers a
  have field := (a.input.packetValues valid h.atSlot live).1
  have target : (space a).toNat = a.input.x.space := a.input.space_nat
  have same : spaceBits (infoW a.input item) = space a ↔ pkt.space = a.input.x.space := by
    rw [← field,← target];exact ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
  have pc : At (a := a) l s 244 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let w := infoW a.input item
  have sh := one_srli (src := 5) (dst := 6) e pc (by decide) (by decide) (by decide) w info 16 rfl
  let u := regStep l.actualEntry 244 s 6 (w >>> 16)
  have cu : At (a := a) l u 248 := sh.2
  have mask := one_andi (src := 6) (dst := 6) e cu (by decide) (by decide) (by decide)
    (w >>> 16) (word_set (by decide) _) 255 rfl
  let v := regStep l.actualEntry 248 u 6 (spaceBits w)
  have cv : At (a := a) l v 252 := mask.2
  have br := one_branch (lhs := 6) (rhs := 18) (target := 196) e cv (by decide)
    .ne (-56) (spaceBits (infoW a.input item)) (space a) (by decide) (by decide)
    (word_set (by decide) _) (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,ne_eq,same] at br
  unfold spaceTestTrace event
  rw [buffer_entry e]
  by_cases test : pkt.space ≠ a.input.x.space
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    exact ⟨_,sh.1.append (mask.1.append br.1),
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
      jump_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    exact ⟨_,sh.1.append (mask.1.append br.1),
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
      skip_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

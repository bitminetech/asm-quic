import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCPhase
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


variable {d : Children l} {off : Nat}

theorem pc_test (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : PCFrame a s 466) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      PCFrame a t (if span a.input.x = 0 then 480 else 472) := by
  let p := buffers a
  have isZero : spanWord a.input.x = 0 ↔ span a.input.x = 0 := by
    rw [← a.input.spanValue valid ne]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have pc := h.pc
  have atSite : At (a := a) l s 466 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have scope := (stackScope e 176 (by decide) (by decide)).1
  have rd := one_load8 (src := 2) (dst := 5) e atSite (by decide) (by decide) (by decide)
    (frame p) h.sp 176 rfl (slot p 176) rfl scope
  have z : mappedBytes (mapping a s) (slot p 176) 8 = spanWord a.input.x :=
    (mappedWord (stackFit e.geometry (d := 176) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.span
  dsimp only at rd
  rw [z] at rd
  let u := regStep l.actualEntry 466 s 5 (spanWord a.input.x)
  have cu : At (a := a) l u 468 := rd.2
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 0) (target := 480) e cu (by decide)
    .eq 12 (spanWord a.input.x) 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (spanWord a.input.x) 0 =
      decide (span a.input.x = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,isZero]
  dsimp only at br
  simp only [test,decide_eq_true_eq] at br
  have conn : HasWord u 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  unfold skipPCTrace event
  rw [buffer_entry e]
  by_cases zero : span a.input.x = 0
  · rw [if_pos zero,if_pos zero] at br
    rw [if_pos zero]
    refine ⟨_,?_,⟨⟨jump_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,h.reduced,
      jump_keeps conn (by decide) (by decide),h.span⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1
  · rw [if_neg zero,if_neg zero] at br
    rw [if_neg zero]
    refine ⟨_,?_,⟨⟨skip_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,h.reduced,
      skip_keeps conn (by decide) (by decide),h.span⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1

end Quic.DetectLoss.Machine.RISCV64

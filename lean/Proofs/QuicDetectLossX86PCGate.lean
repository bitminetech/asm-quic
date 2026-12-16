import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCPhase
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem pc_test (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : PCFrame a s 664) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      PCFrame a t (if span a.input.x = 0 then 685 else 672) := by
  let p := buffers a
  have isZero : spanWord a.input.x = 0 ↔ span a.input.x = 0 := by
    rw [← a.input.spanValue valid ne]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have pc := h.pc
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 664
  let t := scalar p.entry u 670
  have path :=
    scalarStep (s := s) 664 (by decide) image pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 664 ≠ 708) h))
      (scalarStep (s := u) 670 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 670 ≠ 708) h)) (.stop t))
  have flag : u.flags.zf = true ↔ span a.input.x = 0 := by
    change (HeapFree.X86_64.cmp s .q (s.mem.readSize .q (s.regs.rsp+96)) 0).flags.zf = true ↔ _
    rw [HeapFree.X86_64.comparison_zero,decide_eq_true_eq,h.sp]
    exact (congrArg (· = (0 : Address)) h.span).to_iff.trans isZero
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.reduced,h.connPtr,h.span⟩⟩
  · simpa only [skipPCTrace,observe,h.sp,slot] using path
  · change addr p.entry (if u.flags.zf then 685 else 672) = addr p.entry _
    simp only [flag]

end Quic.DetectLoss.Machine.X86_64

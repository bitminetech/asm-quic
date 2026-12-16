import Proofs.QuicDetectLossX86AckRead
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.HeapFree.X86_64 (cmp comparison_zero)

def checkTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 91,4,[]⟩,⟨addr p.entry 95,6,[]⟩]

theorem ack_check (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (h : AckState a s 91) :
    ∃ t, Steps (buffers a).entry (checkTrace (buffers a)) s t ∧
      AckState a t (if a.input.x.largestAcked = none then 685 else 101) := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 91
  let t := scalar p.entry u 95
  have path : Steps p.entry (checkTrace p) s t :=
    scalarStep (s := s) 91 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 91 ≠ 708) h))
      (scalarStep (s := u) 95 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 95 ≠ 708) h)) (.stop t))
  have flag : u.flags.zf = true ↔ a.input.x.largestAcked = none := by
    change (cmp s .q s.regs.rax (-1)).flags.zf = true ↔ _
    rw [comparison_zero,h.value,decide_eq_true_eq]
    exact a.input.no_ack valid
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number,h.value⟩
  change addr p.entry (if u.flags.zf then 685 else 101) = _
  simp only [flag,p]

end Quic.DetectLoss.Machine.X86_64

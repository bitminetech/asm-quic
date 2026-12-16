import Proofs.QuicDetectLossScanRead
import Proofs.QuicDetectLossX86SeedRun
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

open Quic.HeapFree.X86_64 (cmp comparison_zero)

def sizeTrace (p : Buffers) (c : Address) : List Event :=
  [⟨addr p.entry 236,8,[(.read,c+2216,8)]⟩,⟨addr p.entry 244,6,[]⟩]

theorem size_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (h : Initialized a s 236) :
    ∃ t, Steps (buffers a).entry (sizeTrace (buffers a) (connection a)) s t ∧
      Initialized a t (if a.input.x.occupied = [] then 636 else 250) := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 236
  let t := scalar p.entry u 244
  have path :=
    scalarStep (s := s) 236 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 236 ≠ 708) h))
      (scalarStep (s := u) 244 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 244 ≠ 708) h)) (.stop t))
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have num : s.mem.readSize .q (s.regs.rbx+2216) = 0 ↔ a.input.x.occupied = [] := by
    rw [h.connPtr,prior_word h.view e f]
    exact empty_test a.input valid
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,h.seeds⟩
  · simpa only [sizeTrace,observe,h.connPtr] using path
  · change addr p.entry (if (cmp s .q (s.mem.readSize .q (s.regs.rbx+2216)) 0).flags.zf then 636 else 250) = _
    simp only [comparison_zero,decide_eq_true_eq,num,p]

end Quic.DetectLoss.Machine.X86_64

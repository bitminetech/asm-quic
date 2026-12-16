import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86EmptySpan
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

open Quic.HeapFree.X86_64 (logic flag_zero cmp comparison_zero)

def noBarrierTrace (p : Buffers) : List Event := [⟨addr p.entry 547,3,[]⟩,⟨addr p.entry 550,2,[]⟩]

theorem noBarrier_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tracking a s i item 547 q)
    (time : s.regs.r8 = packetTimeW a.input item) (ack : s.regs.rdx = bar) (word : s.regs.r9 = earliestW q.2) :
    ∃ t, Steps (buffers a).entry (noBarrierTrace (buffers a)) s t ∧
      Tracking a t i item (if bar = 0 then 565 else 552) q ∧
      t.regs.r8 = packetTimeW a.input item ∧ t.regs.rdx = bar ∧ t.regs.r9 = earliestW q.2 := by
  let p := buffers a
  let u : Cpu := {logic s .q s.regs.rdx with rip := addr p.entry 550}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 565 else 552)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (noBarrierTrace p) s t :=
    scalarStep (s := s) 547 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 547 ≠ 708) h))
      (scalarStep (s := u) 550 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 550 ≠ 708) h)) (.stop t))
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,time,ack,word⟩
  change addr p.entry (if (logic s .q s.regs.rdx).flags.zf then 565 else 552) = _
  simp only [flag_zero,ack,decide_eq_true_eq,p]

end Quic.DetectLoss.Machine.X86_64

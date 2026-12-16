import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SpanDiff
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

open Quic.HeapFree.X86_64 (cmp comparison_zero comparison_carry)

def compareSpanTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 578,5,[(.read,frame p+96,8)]⟩,⟨addr p.entry 583,2,[]⟩]

theorem compareSpan_run (e : Loaded l a) (targets : Targets (buffers a)) {st : SpanSweep}
    (h : Tracking a s i item 578 (rows,some st)) (diff : s.regs.r8 = widthW st) :
    ∃ t, Steps (buffers a).entry (compareSpanTrace (buffers a)) s t ∧
      Tracking a t i item (if (widthW st).toNat ≤ (bestW (some st)).toNat then 590 else 585) (rows,some st) ∧
      t.regs.r8 = widthW st := by
  let p := buffers a
  let u : Cpu := {cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+96)) with rip := addr p.entry 583}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.cf || u.flags.zf then 590 else 585)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 578 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 578 ≠ 708) h))
      (scalarStep (s := u) 583 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 583 ≠ 708) h)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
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
    h.record⟩,diff⟩
  · simpa only [compareSpanTrace,observe,h.sp] using path
  · have old : s.mem.readSize .q (s.regs.rsp+96) = bestW (some st) := by rw [h.sp];exact h.span
    have flag : (u.flags.cf || u.flags.zf) = true ↔
        (widthW st).toNat ≤ (bestW (some st)).toNat := by
      change ((cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+96))).flags.cf ||
        (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+96))).flags.zf) = true ↔ _
      rw [comparison_zero,comparison_carry,diff,old]
      have eq (x y : Address) : x = y ↔ x.toNat = y.toNat :=
        ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
      simp only [Bool.or_eq_true,decide_eq_true_eq,eq];omega
    change addr p.entry (if u.flags.cf || u.flags.zf then 590 else 585) = _
    simp only [flag,p]

end Quic.DetectLoss.Machine.X86_64

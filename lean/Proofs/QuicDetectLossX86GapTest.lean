import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Selection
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

open Quic.HeapFree.X86_64 (cmp comparison_carry)

def gapTestTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 390,5,[(.read,frame p+16,8)]⟩,⟨addr p.entry 395,3,[]⟩,⟨addr p.entry 398,4,[]⟩,⟨addr p.entry 402,2,[]⟩]

theorem gapTest_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 390)
    (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (gapTestTrace (buffers a)) s t ∧
      Visiting a t i item (if 3 ≤ (largest a - packetNumberW a.input item).toNat then 447 else 404) ∧
      t.regs.rcx = infoW a.input item ∧
      t.regs.rdx = packetNumberW a.input item ∧
      t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsp+16)},rip := addr p.entry 395}
  let v : Cpu := {cmp u .q u.regs.r9 u.regs.rdx with
    regs := {u.regs with r9 := u.regs.r9 - u.regs.rdx},rip := addr p.entry 398}
  let w : Cpu := {cmp v .q v.regs.r9 3 with rip := addr p.entry 402}
  let t : Cpu := {w with rip := addr p.entry (if !w.flags.cf then 447 else 404)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 390 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 390 ≠ 708) h))
      (scalarStep (s := u) 395 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 395 ≠ 708) h))
        (scalarStep (s := v) 398 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 398 ≠ 708) h))
          (scalarStep (s := w) 402 (by decide) image rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 402 ≠ 708) h)) (.stop t))))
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
    h.record⟩,info,pn,time⟩
  · simpa only [gapTestTrace,observe,h.sp] using path
  · have st : s.mem.readSize .q (s.regs.rsp+16) = largest a := by rw [h.sp];exact h.number
    have val : v.regs.r9 = largest a - packetNumberW a.input item := by rw [← st,← pn]
    have flag : w.flags.cf = decide ((largest a - packetNumberW a.input item).toNat < 3) := by
      change (cmp v .q v.regs.r9 3).flags.cf = _
      rw [comparison_carry,val] <;> rfl
    change addr p.entry (if !w.flags.cf then 447 else 404) = _
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt,p] <;> rfl

end Quic.DetectLoss.Machine.X86_64

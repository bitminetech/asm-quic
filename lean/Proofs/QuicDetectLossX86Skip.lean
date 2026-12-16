import Proofs.QuicDetectLossX86SizeTest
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
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def skipCCTrace (p : Buffers) : List Event := [⟨addr p.entry 636,6,[(.read,slot p 24,8)]⟩,⟨addr p.entry 642,2,[]⟩]

theorem skipCC (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 636) (zero : s.mem.readSize .q (slot (buffers a) 24) = 0) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      Control a t ∧ t.rip = addr (buffers a).entry 664 ∧ t.mem = s.mem := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 636
  let t := scalar p.entry u 642
  have path :=
    scalarStep (s := s) 636 (by decide) image pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 636 ≠ 708) h))
      (scalarStep (s := u) 642 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 642 ≠ 708) h)) (.stop t))
  have flag : u.flags.zf = true := by
    change (HeapFree.X86_64.cmp s .q (s.mem.readSize .q (s.regs.rsp+24)) 0).flags.zf = true
    rw [HeapFree.X86_64.comparison_zero,decide_eq_true_eq,h.sp];exact zero
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,rfl⟩
  · simpa only [skipCCTrace,observe,h.sp,slot] using path
  · change addr p.entry (if u.flags.zf then 664 else 644) = _
    rw [if_pos flag]

def skipPCTrace (p : Buffers) : List Event := [⟨addr p.entry 664,6,[(.read,slot p 96,8)]⟩,⟨addr p.entry 670,2,[]⟩]

theorem skipPC (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 664) (zero : s.mem.readSize .q (slot (buffers a) 96) = 0) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      Control a t ∧ t.rip = addr (buffers a).entry 685 ∧ t.mem = s.mem := by
  let p := buffers a
  have image := h.image e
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
  have flag : u.flags.zf = true := by
    change (HeapFree.X86_64.cmp s .q (s.mem.readSize .q (s.regs.rsp+96)) 0).flags.zf = true
    rw [HeapFree.X86_64.comparison_zero,decide_eq_true_eq,h.sp];exact zero
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,rfl⟩
  · simpa only [skipPCTrace,observe,h.sp,slot] using path
  · change addr p.entry (if u.flags.zf then 685 else 672) = _
    rw [if_pos flag]

end Quic.DetectLoss.Machine.X86_64

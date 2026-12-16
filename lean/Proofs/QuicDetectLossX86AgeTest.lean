import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SentinelTest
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

open Quic.HeapFree.X86_64 (cmp comparison_zero comparison_carry)

def ageTestTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 411,4,[(.read,frame p,8)]⟩,⟨addr p.entry 415,2,[]⟩]

theorem ageTest_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 411)
    (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (ageTestTrace (buffers a)) s t ∧
      Visiting a t i item (if (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat then 447 else 417) ∧
      t.regs.rcx = infoW a.input item ∧
      t.regs.rdx = packetNumberW a.input item ∧
      t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  let u : Cpu := {cmp s .q s.regs.r8 (s.mem.readSize .q s.regs.rsp) with rip := addr p.entry 415}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.cf || u.flags.zf then 447 else 417)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 411 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 411 ≠ 708) h))
      (scalarStep (s := u) 415 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 415 ≠ 708) h)) (.stop t))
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
  · simpa only [ageTestTrace,observe,h.sp] using path
  · have st : s.mem.readSize .q s.regs.rsp = cutoffW a.input.x := by
      rw [h.sp];simpa [slot] using h.cutoff
    have flag : (u.flags.cf || u.flags.zf) = true ↔
        (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat := by
      change ((cmp s .q s.regs.r8 (s.mem.readSize .q s.regs.rsp)).flags.cf ||
        (cmp s .q s.regs.r8 (s.mem.readSize .q s.regs.rsp)).flags.zf) = true ↔ _
      rw [comparison_zero,comparison_carry,time,st]
      have same (x y : Address) : x = y ↔ x.toNat = y.toNat :=
        ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
      simp only [Bool.or_eq_true,decide_eq_true_eq,same]
      omega
    change addr p.entry (if u.flags.cf || u.flags.zf then 447 else 417) = _
    simp only [flag,p]

end Quic.DetectLoss.Machine.X86_64

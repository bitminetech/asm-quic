import Proofs.QuicDetectLossDeadlineRule
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Decision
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

def dueTrace (p : Buffers) : List Event := [⟨addr p.entry 417,3,[]⟩,⟨addr p.entry 420,6,[]⟩]

theorem due_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 417)
    (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (dueTrace (buffers a)) s t ∧
      Visiting a t i item (if (candidateW a.input item).toNat < (packetTimeW a.input item).toNat then 291 else 426) ∧
      t.regs.r8 = candidateW a.input item := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with r8 := s.regs.r8+s.regs.r13},
                         flags := Flags.add .q s.regs.r8 s.regs.r13 s.flags,rip := addr p.entry 420}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.cf then 291 else 426)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (dueTrace p) s t :=
    scalarStep (s := s) 417 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 417 ≠ 708) h))
      (scalarStep (s := u) 420 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 420 ≠ 708) h)) (.stop t))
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
    h.record⟩,?_⟩
  · have carry : u.flags.cf = true ↔ (candidateW a.input item).toNat < (packetTimeW a.input item).toNat := by
      change (Flags.add .q s.regs.r8 s.regs.r13 s.flags).cf = true ↔ _
      rw [addCarry,time,h.delay,decide_eq_true_eq,BitVec.add_comm,wrapped,candidateW,wrapped,Nat.add_comm]
    change addr p.entry (if u.flags.cf then 291 else 426) = _
    simp only [carry,p]
  · change s.regs.r8 + s.regs.r13 = _
    rw [time,h.delay];rfl

end Quic.DetectLoss.Machine.X86_64

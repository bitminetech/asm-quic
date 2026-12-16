import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Due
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

def compareDeadlineTrace (p : Buffers) (b : Address) : List Event :=
  [⟨addr p.entry 426,5,[(.read,b+56,8)]⟩,⟨addr p.entry 431,6,[]⟩]

theorem compareDeadline_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : Visiting a s i item 426) (sum : s.regs.r8 = candidateW a.input item)
    : ∃ t, Steps (buffers a).entry (compareDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Visiting a t i item (if (deadlineW a.input.x i).toNat ≤ (candidateW a.input item).toNat then 291 else 437) ∧ t.regs.r8 = candidateW a.input item := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have val := Progress.deadlineWord (a := a.input) h.progress valid
  let u : Cpu := {cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.r12+56)) with rip := addr p.entry 431}
  let t : Cpu := {u with rip := addr p.entry (if !u.flags.cf then 291 else 437)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 426 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 426 ≠ 708) h))
      (scalarStep (s := u) 431 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 431 ≠ 708) h)) (.stop t))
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
    h.record⟩,sum⟩
  · simpa only [compareDeadlineTrace,observe,h.ptr] using path
  · have cur : s.mem.readSize .q (s.regs.r12+56) = deadlineW a.input.x i := by
      rw [h.ptr];exact (prior_word same e f).trans val
    have flag : u.flags.cf = decide ((candidateW a.input item).toNat < (deadlineW a.input.x i).toNat) := by
      change (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.r12+56))).flags.cf = _
      rw [comparison_carry,sum,cur]
    change addr p.entry (if !u.flags.cf then 291 else 437) = _
    simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt,p]

end Quic.DetectLoss.Machine.X86_64

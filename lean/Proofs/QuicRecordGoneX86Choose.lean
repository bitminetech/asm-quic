import Proofs.QuicRecordGoneX86Prep
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def chooseTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 196,3,[]⟩,⟨addr p.entry 199,5,[]⟩,⟨addr p.entry 204,3,[]⟩,⟨addr p.entry 207,2,[]⟩]

theorem choose_run (e : Loaded l a) (targets : Targets (buffers a))
    {i : Nat} (h : Cursor a s i 196) :
    ∃ t, Steps (buffers a).entry (chooseTrace (buffers a)) s t ∧
      Prepared a t i (decision a) ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 196
  let v := scalar p.entry u 199
  let w := scalar p.entry v 204
  let t := scalar p.entry w 207
  have path := scalarStep (s := s) 196 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 196 ≠ 262) h))
    (scalarStep (s := u) 199 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 199 ≠ 262) h))
      (scalarStep (s := v) 204 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 204 ≠ 262) h))
        (scalarStep (s := w) 207 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 207 ≠ 262) h)) (.stop t))))
  have test : w.flags.zf = (!(req a).acknowledged) := by
    change (Flags.logic .q s.regs.r12 v.undefBit.1 s.flags).zf = _
    rw [h.ack,← ack_test]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  refine ⟨t,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
    h.ack,h.cursor,h.remaining⟩,h.base,?_,h.cursor⟩,fun _ _ => rfl⟩
  · change addr p.entry (if w.flags.zf then 216 else 209) = _
    rw [test]
    unfold decision
    cases (req a).acknowledged <;> rfl
  · change s.regs.rsp + 32 = _
    rw [h.sp,local_arg];rfl

end Quic.RecordGone.X86_64
import Proofs.QuicRecordGoneX86Init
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


def testTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 188,6,[(.read,frame p+8,8)]⟩,⟨addr p.entry 194,2,[]⟩]

theorem test_run (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Cursor a s i 188) (hi : i ≤ (frames a).length) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a)) s t ∧
      Cursor a t i (if i = (frames a).length then 246 else 196) ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 188
  let t := scalar p.entry u 194
  have path := scalarStep (s := s) 188 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 188 ≠ 262) h))
    (scalarStep (s := u) 194 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 194 ≠ 262) h)) (.stop t))
  have zero : u.flags.zf = decide (i = (frames a).length) := by
    change (Flags.sub .q (s.mem.readSize .q (s.regs.rsp + 8)) 0 s.flags).zf = _
    rw [h.sp,h.remaining]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc_q]
    exact left_end a hi
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
    h.ack,h.cursor,h.remaining⟩,fun _ _ => rfl⟩
  · simpa only [testTrace,observe,h.sp] using path
  · change addr p.entry (if u.flags.zf then 246 else 196) = _
    simp only [zero,decide_eq_true_eq,p]

end Quic.RecordGone.X86_64
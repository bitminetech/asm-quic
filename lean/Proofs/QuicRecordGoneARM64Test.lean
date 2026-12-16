import Proofs.QuicRecordGoneARM64Init
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def testTrace (p : Buffers) : List Event :=
  [⟨p.entry+148,4,[]⟩]

theorem test_run (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 148) (hi : i ≤ (frames a).length) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a)) s t ∧
      Cursor a t i (if i = (frames a).length then 208 else 152) ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have branch : scalar s 37 =
      if left a i = 0 then s.setPC (s.pc + 60) else s.advancePC := by
    have value : s.readReg64 (.gpr 24#5) = left a i := h.remaining
    change (program 0).evalInst (.cbz .W64 false (.gpr 24) 60) s = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,value]
  have step := scalarStep (s := s) ⟨37,by decide⟩ (h.image e) h.running h.pc trivial
    (.stop (scalar s 37))
  have pc : s.pc = p.entry + 148 := h.pc
  simp only [branch,left_end a hi] at step
  split at step <;> rename_i q
  · rw [if_pos q]
    refine ⟨_,step,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
      h.ack,h.detail,h.cursor,h.remaining⟩,fun _ _ => rfl⟩
    change s.pc + 60 = _
    rw [pc,BitVec.add_assoc];rfl
  rw [if_neg q]
  refine ⟨_,step,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
    h.ack,h.detail,h.cursor,h.remaining⟩,fun _ _ => rfl⟩
  change s.pc + 4 = _
  rw [pc,BitVec.add_assoc];rfl

end Quic.RecordGone.ARM64
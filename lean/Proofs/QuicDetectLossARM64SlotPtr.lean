import Proofs.QuicDetectLossSlotFields
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordFound
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

def slotPtrTrace (p : Buffers) : List Event :=
  [⟨p.entry+256,4,[(.read,frame p+104,8)]⟩,⟨p.entry+260,4,[]⟩]

theorem slotPtr_run (e : Loaded l a)
    (h : Scanning a s i 256) (word : getWork (buffers a) s.mem 8 = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (slotPtrTrace (buffers a)) s t ∧ Scanning a t i 264 ∧
      reg t 0 = slotPtr (buffers a) item := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+104)),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 0 (reg u 27 + reg u 0),pc := u.pc+4}
  have image := h.toControl.image e
  have grant : Grant s 64 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canRead (s.sp+104) 8 = true
      rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 104 8 (by decide) (by decide))))))
  have pcu : u.pc = p.entry + 260 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 264 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨64,by decide⟩ image h.running h.pc grant
      (scalarStep (s := u) ⟨65,by decide⟩ image h.running pcu trivial (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 0 _).write 0 _).read j = _
    simp [RegFile.read,RegFile.write,n0]

  refine ⟨t,?_,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.bound,h.progress,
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
    h.remaining⟩,?_⟩
  · simpa only [slotPtrTrace,observe,h.sp] using path
  · change reg s 27 + s.mem.read64 (s.sp+104) = _
    rw [h.sp,h.base];exact congrArg ((buffers a).state + ·) word

end Quic.DetectLoss.Machine.ARM64

import Proofs.QuicDetectLossReadSlot
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Visiting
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

def infoTrace (p : Buffers) (b : Address) : List Event := [⟨p.entry+268,4,[(.read,b+16,8)]⟩]

theorem info_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (h : Visiting a s i item 268) :
    ∃ t, Steps (buffers a).entry (infoTrace (buffers a) (slotPtr (buffers a) item)) s t ∧
      Visiting a t i item 272 ∧ reg t 9 = infoW a.input item := by
  let p := buffers a
  have f : Field p (slotPtr p item+16) (item.offset+16) :=
    a.input.slotField valid h.atSlot 16 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).slot_word valid store h.atSlot 16 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  let t := scalar s 67
  have rd : Grant s 67 := by
    change s.mem.canRead (reg s 0+16) 8 = true
    rw [h.record];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have path := scalarStep (s := s) ⟨67,by decide⟩ (h.toControl.image e) h.running h.pc rd (.stop t)
  have pct : t.pc = p.entry + 272 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]

  refine ⟨t,?_,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
  · simpa only [infoTrace,observe,h.record] using path
  · change s.mem.read64 (reg s 0+16) = _
    rw [h.record];exact val

end Quic.DetectLoss.Machine.ARM64

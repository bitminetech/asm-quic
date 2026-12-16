import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SpaceTest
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

def readNumberTrace (p : Buffers) (b : Address) : List Event := [⟨p.entry+292,4,[(.read,b,8)]⟩]

theorem readNumber_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (h : Visiting a s i item 292)
    (info : reg s 9 = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (readNumberTrace (buffers a) (slotPtr (buffers a) item)) s t ∧
      Visiting a t i item 296 ∧ reg t 9 = infoW a.input item ∧ reg t 10 = packetNumberW a.input item := by
  let p := buffers a
  have f : Field p (slotPtr p item) (item.offset) := by
    simpa using a.input.slotField valid h.atSlot 0 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).slot_word valid store h.atSlot 0 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  let t : State := {s with regs := s.regs.write 10 (s.mem.read64 (reg s 0)),pc := s.pc+4}
  have rd : Grant s 73 := by
    change s.mem.canRead (reg s 0) 8 = true
    rw [h.record];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have path := scalarStep (s := s) ⟨73,by decide⟩ (h.toControl.image e) h.running h.pc rd (.stop t)
  have pct : t.pc = p.entry + 296 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n10]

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
    h.record⟩,info,?_⟩
  · simpa only [readNumberTrace,observe,h.record] using path
  · change s.mem.read64 (reg s 0) = _
    rw [h.record];exact val

end Quic.DetectLoss.Machine.ARM64

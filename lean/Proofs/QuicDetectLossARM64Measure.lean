import Proofs.QuicDetectLossARM64Clock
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def measureTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+104,4,[(.read,c+2256,8)]⟩,⟨p.entry+108,4,[(.read,c+2272,8)]⟩]

theorem measure_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : ClockState a s 104) :
    ∃ t, Steps (buffers a).entry (measureTrace (buffers a) (connection a)) s t ∧ Measured a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2256)),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 10 (u.mem.read64 (reg u 19+2272)),pc := u.pc+4}
  have f : Field p (connection a+2256) (a.input.c+2256) := a.input.connField 2256 (by decide) (by decide)
  have g : Field p (connection a+2272) (a.input.c+2272) := a.input.connField 2272 (by decide) (by decide)
  have ptr : reg u 19 = connection a := h.connPtr
  have rd : Grant s 26 := by
    change s.mem.canRead (reg s 19+2256) 8 = true
    rw [h.connPtr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have rd' : Grant u 27 := by
    change s.mem.canRead (reg u 19+2272) 8 = true
    rw [ptr];exact h.writes.readable _ _ (e.readable _ _ (.inl (g.area e.geometry)))
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 108 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 112 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨26,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨27,by decide⟩ image h.running pcu rd' (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]

  refine ⟨t,?_,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,?_,?_⟩
  · simpa only [measureTrace,observe,h.connPtr,ptr] using path
  · change s.mem.read64 (reg s 19+2256) = _
    rw [h.connPtr,prior_word h.view e f];exact a.input.latest valid
  · change s.mem.read64 (reg u 19+2272) = _
    rw [ptr,prior_word h.view e g];exact a.input.smooth valid

end Quic.DetectLoss.Machine.ARM64

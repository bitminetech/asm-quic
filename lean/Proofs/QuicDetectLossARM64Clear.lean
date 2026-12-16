import Proofs.QuicDetectLossARM64Timer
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

def clearTrace (p : Buffers) (ptr : Address) : List Event :=
  [⟨p.entry+72,4,[(.read,frame p+120,8)]⟩,⟨p.entry+76,4,[]⟩,⟨p.entry+80,4,[]⟩,
    ⟨p.entry+84,4,[]⟩,⟨p.entry+88,4,[(.write,ptr+56,8)]⟩]

theorem clear_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (spacePtr a)) s t ∧ Reset a t := by
  let p := buffers a
  have image := h.toControl.image e
  let u : State := {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+120)), pc := s.pc+4}
  let v : State := {u with regs := u.regs.write 0 (reg s 19 + reg u 0), pc := u.pc+4}
  let w : State := {v with regs := v.regs.write 21 (reg v 0), pc := v.pc+4}
  let y : State := {w with regs := w.regs.write 9 (-1), pc := w.pc+4}
  let t : State := {y with mem := s.mem.write64 (reg y 21+56) (-1), pc := y.pc+4}
  have ptr : reg y 21 = spacePtr a := by
    change reg s 19 + s.mem.read64 (s.sp+120) = _
    rw [h.sp,h.connPtr,show s.mem.read64 (frame p+120) = spaceResult a from h.result];rfl
  have rd : Grant s 18 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 120 8 (by decide) (by decide))))))
  have wr : Grant y 22 := by
    change s.mem.canWrite (reg y 21+56) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl ((timer_field a).area e.geometry))
  have pcu : u.pc = p.entry + 76 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 80 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 84 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pcy : y.pc = p.entry + 88 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 92 := by
    change y.pc + 4 = _
    rw [pcy,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨18,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨19,by decide⟩ image h.running pcu trivial
        (scalarStep (s := v) ⟨20,by decide⟩ image h.running pcv trivial
          (scalarStep (s := w) ⟨21,by decide⟩ image h.running pcw trivial
            (scalarStep (s := y) ⟨22,by decide⟩ image h.running pcy wr (.stop t)))))
  have mem : t.mem = s.mem.write64 (spacePtr a+56) (-1) := by
    change s.mem.write64 (reg y 21+56) (-1) = _
    rw [ptr]
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ bound)
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ bound)
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((((s.regs.write 0 _).write 0 _).write 21 _).write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n21,n9]
  have done := h.toControl.store (t := t) e h.view (timer_field a) (-1) mem h.running h.sp fixed
  refine ⟨t,?_,done.1,pct,h.base,h.index,h.connPtr,ptr,done.2⟩
  simpa only [clearTrace,observe,ptr,h.sp] using path

end Quic.DetectLoss.Machine.ARM64

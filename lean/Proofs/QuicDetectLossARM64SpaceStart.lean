import Proofs.QuicDetectLossARM64PN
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
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def spaceSetup (p : Buffers) : List Event :=
  [⟨p.entry+52,4,[]⟩,⟨p.entry+56,4,[(.write,frame p+112,8)]⟩,
    ⟨p.entry+60,4,[]⟩,⟨p.entry+64,4,[]⟩]

theorem space_start (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : Selected a s 52) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := by rw [show (space a).toNat = _ from a.input.space_nat]; exact Nat.lt_succ_of_le valid
  let u : State := {s with regs := s.regs.write 1 (space a), pc := s.pc+4}
  let v : State := {u with mem := s.mem.write64 (u.sp + 112) (space a), pc := u.pc+4}
  let w : State := {v with regs := v.regs.write 0 (v.sp+112), pc := v.pc+4}
  let t : State := {w with regs := w.regs.write 1 (w.sp+120), pc := w.pc+4}
  have op : scalar s 13 = u := by
    change (s.writeReg64 (.gpr 1) (reg s 20)).advancePC = _
    rw [h.index];rfl
  have sp : u.sp = frame p := h.sp
  have grant : Grant u 14 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [sp]
      have al := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (u.sp + 112) 8 = true
      rw [sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 112 8 (by decide) (by decide)))
  have pcu : u.pc = p.entry + 56 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 60 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 64 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 68 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have mem : v.mem = putLocal p s.mem 0 (space a) := by
    change s.mem.write64 (u.sp + 112) (space a) = _
    rw [sp];rfl
  have fixed : Fixed a v := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n1 : j ≠ 1#5 := by intro hj; rw [hj] at bound; exact (by decide : ¬18 ≤ (1#5).toNat) bound
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 1 (space a)).read j = _
    simp [RegFile.read,RegFile.write,n1]
  obtain ⟨hv,vv,rd⟩ := Control.localStore (t := v) e h.toControl h.view 0 (by decide)
    (space a) mem h.running h.sp fixed
  have ct : Control a t := by
    refine ⟨hv.running,hv.sp,?_,hv.saved,hv.writes⟩
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n1 : j ≠ 1#5 := by intro hj; rw [hj] at bound; exact (by decide : ¬18 ≤ (1#5).toNat) bound
    have n0 : j ≠ 0#5 := by intro hj; rw [hj] at bound; exact (by decide : ¬18 ≤ (0#5).toNat) bound
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 1 (space a)).write 0 (v.sp + 112)).write 1 (w.sp + 120)).read j = _
    simp [RegFile.read,RegFile.write,n1,n0]
  have run : Steps p.entry (spaceSetup p) s t := by
    have tail := scalarStep (s := u) ⟨14,by decide⟩ (h.image e) h.running pcu grant
      (scalarStep (s := v) ⟨15,by decide⟩ (hv.image e) h.running pcv trivial
        (scalarStep (s := w) ⟨16,by decide⟩ (hv.image e) h.running pcw trivial (.stop t)))
    rw [← op] at tail
    have path := scalarStep (s := s) ⟨13,by decide⟩ (h.image e) h.running h.pc trivial tail
    simpa only [spaceSetup,observe,op,sp] using path
  obtain ⟨call,entered,_⟩ := launch_site e ct .space pct
  refine ⟨_,run.append call,entered,h.base,h.index,h.connPtr,?_,?_,bound,rd,vv⟩
  · change v.sp + 112 = _
    rw [hv.sp,local_arg];rfl
  · change w.sp + 120 = _
    rw [show w.sp = frame p from hv.sp,local_output];rfl

end Quic.DetectLoss.Machine.ARM64

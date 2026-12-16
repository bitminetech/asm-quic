import Proofs.QuicRecordGoneARM64PN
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


def spaceSetup (p : Buffers) : List Event :=
  [⟨p.entry+96,4,[]⟩,⟨p.entry+100,4,[(.write,frame p+96,8)]⟩,
    ⟨p.entry+104,4,[]⟩,⟨p.entry+108,4,[]⟩]

theorem space_start (e : Loaded l a)
    (h : Ledger a s 96 (afterFlight (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  let u := (s.writeReg64 (.gpr 1) (pn a)).advancePC
  let v := scalar u 25
  let w := scalar v 26
  let t := scalar w 27
  have op : scalar s 24 = u := by
    change (s.writeReg64 (.gpr 1) (evalBitfield .W64 .UBFM (reg s 1) (reg s 22) 16 23)).advancePC = _
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [u,evalBitfield,eq,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide,
      h.detail,index_bits]
    rw [show reg s 22#5 = packed a from h.detail]
    exact congrArg (fun v => (s.writeReg64 (.gpr 1) v).advancePC) (index_bits a)
  have sp : u.sp = frame p := h.sp
  have grant : Grant u 25 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [sp]
      have al := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (u.sp + 96) 8 = true
      rw [sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide)))
  have pcu : u.pc = p.entry + 100 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 104 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 108 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 112 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have mem : v.mem = putLocal p s.mem 0 (pn a) := by
    change s.mem.write64 (u.sp + 96) (pn a) = _
    rw [sp];rfl
  have fixed : Fixed a v := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n1 : j ≠ 1#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 1 (pn a)).read j = _
    simp [RegFile.read,RegFile.write,n1]
  obtain ⟨hv,vv,rd⟩ := Control.localStore (t := v) e h.toControl h.view 0 (by decide)
    (pn a) mem h.running h.sp fixed
  have ct : Control a t := by
    refine ⟨hv.running,hv.sp,?_,hv.saved,hv.writes⟩
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n1 : j ≠ 1#5 := by intro hj; subst j; contradiction
    have n0 : j ≠ 0#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 1 (pn a)).write 0 (v.sp + 96)).write 1 (w.sp + 104)).read j = _
    simp [RegFile.read,RegFile.write,n1,n0]
  have run : Steps p.entry (spaceSetup p) s t := by
    have tail := scalarStep (s := u) ⟨25,by decide⟩ (h.image e) h.running pcu grant
      (scalarStep (s := v) ⟨26,by decide⟩ (hv.image e) h.running pcv trivial
        (scalarStep (s := w) ⟨27,by decide⟩ (hv.image e) h.running pcw trivial (.stop t)))
    rw [← op] at tail
    have path := scalarStep (s := s) ⟨24,by decide⟩ (h.image e) h.running h.pc trivial tail
    simpa only [spaceSetup,observe,op,sp] using path
  obtain ⟨call,entered,_⟩ := launch_site e ct .space pct
  refine ⟨_,run.append call,entered,h.base,h.recPtr,h.connPtr,h.ack,h.detail,?_,?_,rd,vv⟩
  · change v.sp + 96 = _
    rw [hv.sp,local_arg];rfl
  · change w.sp + 104 = _
    rw [show w.sp = frame p from hv.sp,local_output];rfl

end Quic.RecordGone.ARM64
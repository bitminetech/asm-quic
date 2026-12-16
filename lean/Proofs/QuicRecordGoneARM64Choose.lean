import Proofs.QuicRecordGoneARM64Prep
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


def chooseTrace (p : Buffers) : List Event :=
  [⟨p.entry+152,4,[]⟩,⟨p.entry+156,4,[(.write,frame p+96,8)]⟩,
   ⟨p.entry+160,4,[]⟩,⟨p.entry+164,4,[]⟩,⟨p.entry+168,4,[]⟩]

theorem redirect {i : Nat} (h : Prepared a s i 168) (j : Nat) :
    Prepared a (s.setPC (s.pc + BitVec.ofNat 64 j)) i (168+j) := by
  refine ⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.cursor,h.remaining⟩,
    h.stateArg,h.requestArg,h.first⟩
  change s.pc + _ = _
  have pc : s.pc = (buffers a).entry + 168 := h.pc
  rw [pc,BitVec.add_assoc,BitVec.ofNat_add];rfl

theorem choose_run (e : Loaded l a) {i : Nat} (h : Cursor a s i 152) :
    ∃ t, Steps (buffers a).entry (chooseTrace (buffers a)) s t ∧
      Prepared a t i (decision a) ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  let u := scalar s 38
  let v := scalar u 39
  let w := scalar v 40
  let y := scalar w 41
  have sp : u.sp = frame p := h.sp
  have grant : Grant u 39 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (u.sp + 96) 8 = true
      rw [sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide)))
  have mem : v.mem = putLocal p s.mem 0 (offsetWord a i) := by
    change s.mem.write64 (u.sp + 96) (reg s 25 - reg s 27) = _
    rw [sp,h.cursor,h.base,cursorWord];rfl
  have fixed : Fixed a v := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 (reg s 25 - reg s 27)).read j = _
    simp [RegFile.read,RegFile.write,n9]
  obtain ⟨hv,vv,rd⟩ := Control.localStore (t := v) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) (offsetWord a i) mem h.running h.sp fixed
  have fy : Fixed a y := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    have n0 : j ≠ 0#5 := by intro hj; subst j; contradiction
    have n1 : j ≠ 1#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 9 (reg s 25 - reg s 27)).write 0 (reg s 27)).write 1 (w.sp+96)).read j = _
    simp [RegFile.read,RegFile.write,n9,n0,n1]
  have pc : s.pc = p.entry + 152 := h.pc
  have pcu : u.pc = p.entry + 156 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 160 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 164 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pcy : y.pc = p.entry + 168 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have arg : reg y 1 = p.arg os.profile := by
    change w.sp + 96 = _
    rw [show w.sp = frame p from hv.sp,local_arg];rfl
  have branch : scalar y 42 =
      if acked a = 0 then y.setPC (y.pc + 12) else y.advancePC := by
    have value : y.readReg64 (.gpr 21#5) = acked a := h.ack
    change (program 0).evalInst (.cbz .W64 false (.gpr 21) 12) y = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,value]
  have path := scalarStep (s := s) ⟨38,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨39,by decide⟩ (h.image e) h.running pcu grant
      (scalarStep (s := v) ⟨40,by decide⟩ (hv.image e) h.running pcv trivial
        (scalarStep (s := w) ⟨41,by decide⟩ (hv.image e) h.running pcw trivial
          (scalarStep (s := y) ⟨42,by decide⟩ (hv.image e) h.running pcy trivial
            (.stop (scalar y 42))))))
  simp only [branch,ack_mode,observe,sp] at path
  have ready : Prepared a y i 168 :=
    ⟨⟨⟨h.running,h.sp,fy,hv.saved,hv.writes⟩,pcy,h.base,h.recPtr,h.connPtr,
      h.ack,h.detail,h.cursor,h.remaining⟩,h.base,arg,rd⟩
  unfold decision
  cases mode : (req a).acknowledged
  · rw [if_pos mode] at path
    exact ⟨_,path,redirect ready 12,vv⟩
  · rw [if_neg (by rw [mode];decide)] at path
    exact ⟨_,path,redirect ready 4,vv⟩

end Quic.RecordGone.ARM64
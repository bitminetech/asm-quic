import Proofs.QuicRecordGoneARM64Counter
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


def countTrace (p : Buffers) (r : Address) : List Event :=
  [⟨p.entry+116,4,[(.read,frame p + 104,8)]⟩,⟨p.entry+120,4,[]⟩,
   ⟨p.entry+124,4,[(.read,r,8)]⟩,⟨p.entry+128,4,[]⟩,
   ⟨p.entry+132,4,[]⟩,⟨p.entry+136,4,[(.write,r,8)]⟩]

theorem decOne (s : State) :
    scalar s 32 = ((s.writeReg64 (.gpr 9) (reg s 9 - 1)).setPState
      (RecordAt.ARM64.compareFlags (reg s 9) 1)).advancePC := by
  change (program 0).evalInst (.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 1 false) s = _
  have sub : (AddWithCarry64 (reg s 9) 18446744073709551614 true).1 = reg s 9 - 1 := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    bv_omega
  simp [Program.evalInst,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
    State.writeReg,State.writeReg64,State.setPState,RecordAt.ARM64.compareFlags,
    sub,reg]
  erw [sub];rfl

theorem count_store (s : State) (v w : Address) (p : reg s 0 = v) (q : reg s 9 = w) :
    (scalar s 34).mem = s.mem.write64 (v + 488) w := by
  rw [← p,← q];rfl

theorem count_write (e : Loaded l a)
    (h : Ledger a s 136 (afterFlight (arena a a.initial) (req a)))
    (ptr : reg s 0 = spacePtr a) (val : reg s 9 = reduced a) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry+136,4,[(.write,countPtr a,8)]⟩] s t ∧
      Ledger a t 140 (counted a) := by
  have f := countField a
  have grant : Grant s 34 := by
    change s.mem.canWrite (reg s 0 + 488) 8 = true
    rw [ptr,h.writes.writeable];exact e.writable _ _ (.inl (f.area e.geometry))
  let t := scalar s 34
  have path := scalarStep (s := s) ⟨34,by decide⟩ (h.image e) h.running h.pc grant (.stop t)
  have mem : t.mem = s.mem.write64 (countPtr a) (reduced a) := count_store s _ _ ptr val
  have done := h.toControl.store (t := t) e h.view f _ mem h.running h.sp h.fixed
  refine ⟨t,?_,done.1,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,done.2⟩
  · simpa only [observe,ptr,countPtr] using path
  · change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl

theorem decrement (e : Loaded l a) {m : Bytes} {v ptrVal : Address}
    (h : Ledger a s 128 m) (ptr : reg s 0 = ptrVal) (val : reg s 9 = v) :
    ∃ z, Steps (buffers a).entry [⟨(buffers a).entry+128,4,[]⟩,
        ⟨(buffers a).entry+132,4,[]⟩] s z ∧
      Ledger a z 136 m ∧ reg z 0 = ptrVal ∧ reg z 9 = subtract v 1 := by
  let p := buffers a
  let y := ((s.writeReg64 (.gpr 9) (v - 1)).setPState
    (RecordAt.ARM64.compareFlags (v) 1)).advancePC
  let z := (y.writeReg64 (.gpr 9) (subtract v 1)).advancePC
  have image := h.image e
  have sub : scalar s 32 = y := by rw [decOne,val]
  have sel : scalar y 33 = z := select_diff y 9 (v) 1 rfl rfl
  have pcy : y.pc = p.entry + 132 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcz : z.pc = p.entry + 136 := by
    change y.pc + 4 = _
    rw [pcy,BitVec.add_assoc];rfl
  have fixed : Fixed a z := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 (v - 1)).write 9 (subtract v 1)).read j = _
    simp [RegFile.read,RegFile.write,n9]
  have ready : Ledger a z 136 m :=
    ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcz,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
  have value : reg z 9 = subtract v 1 := rfl
  have last := Steps.stop (wrapper := p.entry) z
  have pick := scalarStep (s := y) ⟨33,by decide⟩ image h.running pcy trivial
    (show Steps p.entry [] (scalar y 33) z by rw [sel];exact last)
  rw [← sub] at pick
  have path := scalarStep (s := s) ⟨32,by decide⟩ image h.running h.pc trivial pick
  exact ⟨z,path,ready,ptr,value⟩

theorem count_finish (e : Loaded l a)
    (h : Ledger a s 128 (afterFlight (arena a a.initial) (req a)))
    (ptr : reg s 0 = spacePtr a) (val : reg s 9 = pending a) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry+128,4,[]⟩,⟨(buffers a).entry+132,4,[]⟩,
      ⟨(buffers a).entry+136,4,[(.write,countPtr a,8)]⟩] s t ∧ Ledger a t 140 (counted a) := by
  obtain ⟨z,path,ready,p,v⟩ := decrement e h ptr val
  obtain ⟨t,last,done⟩ := count_write e ready p v
  exact ⟨t,path.append last,done⟩

theorem count_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (countTrace (buffers a) (countPtr a)) s t ∧
      Ledger a t 140 (counted a) := by
  let p := buffers a
  let u := scalar s 29
  let v := scalar u 30
  let w := scalar v 31
  have f := countField a
  have image := h.image e
  have ptr : reg v 0 = spacePtr a := by
    change reg s 19 + s.mem.read64 (s.sp + 104) = _
    rw [h.sp,h.connPtr,show s.mem.read64 (frame p + 104) = spaceWord a from h.result];rfl
  have localRead : Grant s 29 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 104 8 (by decide) (by decide))))))
  have read : Grant v 31 := by
    change s.mem.canRead (reg v 0 + 488) 8 = true
    rw [ptr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have val : reg w 9 = pending a := by
    change s.mem.read64 (reg v 0 + 488) = _
    rw [ptr];exact count_read e h
  have pcu : u.pc = p.entry + 120 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 124 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 128 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have fixed : Fixed a w := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := by intro hj; subst j; contradiction
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 0 (s.mem.read64 (s.sp + 104))).write 0 (reg s 19 + reg u 0)).write 9 (s.mem.read64 (reg v 0 + 488))).read j = _
    simp [RegFile.read,RegFile.write,n0,n9]
  have ready : Ledger a w 128 (afterFlight (arena a a.initial) (req a)) :=
    ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcw,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
  obtain ⟨t,tail,done⟩ := count_finish e ready ptr val
  have path := scalarStep (s := s) ⟨29,by decide⟩ image h.running h.pc localRead
    (scalarStep (s := u) ⟨30,by decide⟩ image h.running pcu trivial
      (scalarStep (s := v) ⟨31,by decide⟩ image h.running pcv read tail))
  refine ⟨t,?_,done⟩
  simpa only [countTrace,countPtr,observe,h.sp,ptr] using path

end Quic.RecordGone.ARM64
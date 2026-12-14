import Proofs.QuicConnFindODCIDARM64Invariant

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

variable {u : State}

theorem test0 (h : Ready base target 11 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [11,12]
      [⟨.read,(slotAddress b ConnAt.tableOffset i) + 4,4⟩]) t ∧
      Ready base target (if u.mem.read32 (slotAddress b ConnAt.tableOffset i + 4) = 0 then 54 else 13) t ∧
      Invariant u b i n t := by
  let a := s
  have fa := f
  have loc := f.slot
  obtain ⟨t11,h12⟩ := stepLoad32 ⟨11,by decide⟩ 9 12 4 h rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 4 4 (by decide))
  let d := rwrite a 9 ((a.mem.read32 (a.readReg64 (g 12) + 4)).setWidth 64)
  have fd : Invariant u b i n d := fa.scratch9 _
  obtain ⟨t12,last⟩ := stepCBZ ⟨12,by decide⟩ 54 .W32 9 168 h12 rfl rfl
  have next : (if d.readReg .W32 (g 9) = 0 then 54 else 13) =
      (if u.mem.read32 (slotAddress b ConnAt.tableOffset i + 4) = 0 then 54 else 13) := by
    have slot : a.readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
    simp [d,rwrite,rload,mread,g,State.readReg32,State.readReg64,State.readReg,State.advancePC,
      State.writeReg64,State.writeReg,RegFile.read,RegFile.write] at slot ⊢
    simp [extendZero,slot,show a.mem = u.mem from fa.mem]
  rw [← next]
  refine ⟨_,?_,last,fd.setPC _⟩
  · have all := t11.append (t12)
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test1 (h : Ready base target 13 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [13,14]
      [⟨.read,(slotAddress b ConnAt.tableOffset i) + 16,8⟩]) t ∧
      Ready base target (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 16) = 0 then 54 else 15) t ∧
      Invariant u b i n t := by
  let a := s
  have fa := f
  have loc := f.slot
  obtain ⟨t13,h14⟩ := stepLoad64 ⟨13,by decide⟩ 9 12 16 h rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 16 8 (by decide))
  let d := rload a 9 12 16
  have fd : Invariant u b i n d := fa.scratch9 _
  obtain ⟨t14,last⟩ := stepCBZ ⟨14,by decide⟩ 54 .W64 9 160 h14 rfl rfl
  have next : (if d.readReg .W64 (g 9) = 0 then 54 else 15) =
      (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 16) = 0 then 54 else 15) := by
    have slot : a.readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
    simp [d,rwrite,rload,mread,g,State.readReg32,State.readReg64,State.readReg,State.advancePC,
      State.writeReg64,State.writeReg,RegFile.read,RegFile.write] at slot ⊢
    simp [extendZero,slot,show a.mem = u.mem from fa.mem]
  rw [← next]
  refine ⟨_,?_,last,fd.setPC _⟩
  · have all := t13.append (t14)
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test2 (h : Ready base target 15 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [15,16,17]
      [⟨.read,(slotAddress b ConnAt.tableOffset i) + 8,8⟩]) t ∧
      Ready base target (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 8) ≠ 1 then 54 else 18) t ∧
      Invariant u b i n t := by
  let a := s
  have fa := f
  have loc := f.slot
  obtain ⟨t15,h16⟩ := stepLoad64 ⟨15,by decide⟩ 9 12 8 h rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 8 8 (by decide))
  let d := rload a 9 12 8
  have fd : Invariant u b i n d := fa.scratch9 _
  obtain ⟨t16,h17⟩ := stepCmpImm ⟨16,by decide⟩ 9 1 h16 rfl
  let cmp := cmpi d 9 1
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t17,last⟩ := stepNE ⟨17,by decide⟩ 54 148 h17 rfl rfl
  have next : (if cmp.pstate.z then 18 else 54) =
      (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 8) ≠ 1 then 54 else 18) := by
    have slot := f.slot
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot ⊢
    simp [slot,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t15.append (t16.append (t17))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test3 (h : Ready base target 18 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [18,19,20]
      [⟨.read,(slotAddress b ConnAt.tableOffset i) + 32,8⟩]) t ∧
      Ready base target (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 32) ≠ u.mem.read64 b.socket then 54 else 21) t ∧
      Invariant u b i n t := by
  let a := s
  have fa := f
  have loc := f.slot
  obtain ⟨t18,h19⟩ := stepLoad64 ⟨18,by decide⟩ 9 12 32 h rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 32 8 (by decide))
  let d := rload a 9 12 32
  have fd : Invariant u b i n d := fa.scratch9 _
  obtain ⟨t19,h20⟩ := stepCmpReg ⟨19,by decide⟩ 9 1 h19 rfl
  let cmp := cmpr d 9 1
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t20,last⟩ := stepNE ⟨20,by decide⟩ 54 136 h20 rfl rfl
  have next : (if cmp.pstate.z then 21 else 54) =
      (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 32) ≠ u.mem.read64 b.socket then 54 else 21) := by
    have slot := f.slot
    have arg := f.sock
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t18.append (t19.append (t20))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test4 (h : Ready base target 21 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [21,22,23]
      [⟨.read,(slotAddress b ConnAt.tableOffset i) + 232,8⟩]) t ∧
      Ready base target (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 232) ≠ u.mem.read64 b.cid then 54 else 24) t ∧
      Invariant u b i n t := by
  let a := s
  have fa := f
  have loc := f.slot
  obtain ⟨t21,h22⟩ := stepLoad64 ⟨21,by decide⟩ 9 12 232 h rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 232 8 (by decide))
  let d := rload a 9 12 232
  have fd : Invariant u b i n d := fa.scratch9 _
  obtain ⟨t22,h23⟩ := stepCmpReg ⟨22,by decide⟩ 9 10 h22 rfl
  let cmp := cmpr d 9 10
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t23,last⟩ := stepNE ⟨23,by decide⟩ 54 124 h23 rfl rfl
  have next : (if cmp.pstate.z then 24 else 54) =
      (if u.mem.read64 (slotAddress b ConnAt.tableOffset i + 232) ≠ u.mem.read64 b.cid then 54 else 24) := by
    have slot := f.slot
    have arg := f.size
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t21.append (t22.append (t23))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test5 (h : Ready base target 24 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [24,25,26,27]
      [⟨.read,(b.cid + 8),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 240,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.cid + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 240) then 54 else 28) t ∧
      Invariant u b i n t := by
  obtain ⟨t24,h25⟩ := stepLoad64 ⟨24,by decide⟩ 9 0 8 h rfl
    (by rw [f.mem,f.cid]; exact grant.cid 8 (by decide))
  let a := rload s 9 0 8
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 0 8).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t25,h26⟩ := stepLoad64 ⟨25,by decide⟩ 13 12 240 h25 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 240 8 (by decide))
  let d := rload a 13 12 240
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t26,h27⟩ := stepCmpReg ⟨26,by decide⟩ 9 13 h26 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t27,last⟩ := stepNE ⟨27,by decide⟩ 54 108 h27 rfl rfl
  have next : (if cmp.pstate.z then 28 else 54) =
      (if u.mem.read64 (b.cid + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 240) then 54 else 28) := by
    have slot := f.slot
    have arg := f.cid
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t24.append (t25.append (t26.append (t27)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.cid,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test6 (h : Ready base target 28 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [28,29,30,31]
      [⟨.read,(b.cid + 16),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 248,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.cid + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 248) then 54 else 32) t ∧
      Invariant u b i n t := by
  obtain ⟨t28,h29⟩ := stepLoad64 ⟨28,by decide⟩ 9 0 16 h rfl
    (by rw [f.mem,f.cid]; exact grant.cid 16 (by decide))
  let a := rload s 9 0 16
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 0 16).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t29,h30⟩ := stepLoad64 ⟨29,by decide⟩ 13 12 248 h29 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 248 8 (by decide))
  let d := rload a 13 12 248
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t30,h31⟩ := stepCmpReg ⟨30,by decide⟩ 9 13 h30 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t31,last⟩ := stepNE ⟨31,by decide⟩ 54 92 h31 rfl rfl
  have next : (if cmp.pstate.z then 32 else 54) =
      (if u.mem.read64 (b.cid + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 248) then 54 else 32) := by
    have slot := f.slot
    have arg := f.cid
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t28.append (t29.append (t30.append (t31)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.cid,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test7 (h : Ready base target 32 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [32,33,34,35]
      [⟨.read,(b.cid + 24),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 256,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.cid + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 256) then 54 else 36) t ∧
      Invariant u b i n t := by
  obtain ⟨t32,h33⟩ := stepLoad64 ⟨32,by decide⟩ 9 0 24 h rfl
    (by rw [f.mem,f.cid]; exact grant.cid 24 (by decide))
  let a := rload s 9 0 24
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 0 24).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t33,h34⟩ := stepLoad64 ⟨33,by decide⟩ 13 12 256 h33 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 256 8 (by decide))
  let d := rload a 13 12 256
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t34,h35⟩ := stepCmpReg ⟨34,by decide⟩ 9 13 h34 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t35,last⟩ := stepNE ⟨35,by decide⟩ 54 76 h35 rfl rfl
  have next : (if cmp.pstate.z then 36 else 54) =
      (if u.mem.read64 (b.cid + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 256) then 54 else 36) := by
    have slot := f.slot
    have arg := f.cid
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t32.append (t33.append (t34.append (t35)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.cid,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test8 (h : Ready base target 36 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [36,37,38,39]
      [⟨.read,b.address,8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 40,8⟩]) t ∧
      Ready base target (if u.mem.read64 b.address ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 40) then 54 else 40) t ∧
      Invariant u b i n t := by
  obtain ⟨t36,h37⟩ := stepLoad64 ⟨36,by decide⟩ 9 2 0 h rfl
    (by rw [f.mem,f.address]; exact grant.address 0 (by decide))
  let a := rload s 9 2 0
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 2 0).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t37,h38⟩ := stepLoad64 ⟨37,by decide⟩ 13 12 40 h37 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 40 8 (by decide))
  let d := rload a 13 12 40
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t38,h39⟩ := stepCmpReg ⟨38,by decide⟩ 9 13 h38 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t39,last⟩ := stepNE ⟨39,by decide⟩ 54 60 h39 rfl rfl
  have next : (if cmp.pstate.z then 40 else 54) =
      (if u.mem.read64 b.address ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 40) then 54 else 40) := by
    have slot := f.slot
    have arg := f.address
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t36.append (t37.append (t38.append (t39)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.address,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test9 (h : Ready base target 40 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [40,41,42,43]
      [⟨.read,(b.address + 8),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 48,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.address + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 48) then 54 else 44) t ∧
      Invariant u b i n t := by
  obtain ⟨t40,h41⟩ := stepLoad64 ⟨40,by decide⟩ 9 2 8 h rfl
    (by rw [f.mem,f.address]; exact grant.address 8 (by decide))
  let a := rload s 9 2 8
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 2 8).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t41,h42⟩ := stepLoad64 ⟨41,by decide⟩ 13 12 48 h41 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 48 8 (by decide))
  let d := rload a 13 12 48
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t42,h43⟩ := stepCmpReg ⟨42,by decide⟩ 9 13 h42 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t43,last⟩ := stepNE ⟨43,by decide⟩ 54 44 h43 rfl rfl
  have next : (if cmp.pstate.z then 44 else 54) =
      (if u.mem.read64 (b.address + 8) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 48) then 54 else 44) := by
    have slot := f.slot
    have arg := f.address
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t40.append (t41.append (t42.append (t43)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.address,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test10 (h : Ready base target 44 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [44,45,46,47]
      [⟨.read,(b.address + 16),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 56,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.address + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 56) then 54 else 48) t ∧
      Invariant u b i n t := by
  obtain ⟨t44,h45⟩ := stepLoad64 ⟨44,by decide⟩ 9 2 16 h rfl
    (by rw [f.mem,f.address]; exact grant.address 16 (by decide))
  let a := rload s 9 2 16
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 2 16).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t45,h46⟩ := stepLoad64 ⟨45,by decide⟩ 13 12 56 h45 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 56 8 (by decide))
  let d := rload a 13 12 56
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t46,h47⟩ := stepCmpReg ⟨46,by decide⟩ 9 13 h46 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t47,last⟩ := stepNE ⟨47,by decide⟩ 54 28 h47 rfl rfl
  have next : (if cmp.pstate.z then 48 else 54) =
      (if u.mem.read64 (b.address + 16) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 56) then 54 else 48) := by
    have slot := f.slot
    have arg := f.address
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t44.append (t45.append (t46.append (t47)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.address,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all


theorem test11 (h : Ready base target 48 s) (f : Invariant u b i n s)
    (grant : Access u.mem b i) :
    ∃ t, Prefix (program base) target s (eventsAt base [48,49,50,51]
      [⟨.read,(b.address + 24),8⟩,⟨.read,(slotAddress b ConnAt.tableOffset i) + 64,8⟩]) t ∧
      Ready base target (if u.mem.read64 (b.address + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 64) then 54 else 52) t ∧
      Invariant u b i n t := by
  obtain ⟨t48,h49⟩ := stepLoad64 ⟨48,by decide⟩ 9 2 24 h rfl
    (by rw [f.mem,f.address]; exact grant.address 24 (by decide))
  let a := rload s 9 2 24
  have fa : Invariant u b i n a := f.scratch9 _
  have loc : (rload s 9 2 24).readReg64 (g 12) = slotAddress b ConnAt.tableOffset i := fa.slot
  obtain ⟨t49,h50⟩ := stepLoad64 ⟨49,by decide⟩ 13 12 64 h49 rfl
    (by rw [fa.mem,fa.slot]; exact grant.slot 64 8 (by decide))
  let d := rload a 13 12 64
  have fd : Invariant u b i n d := fa.scratch13 _
  obtain ⟨t50,h51⟩ := stepCmpReg ⟨50,by decide⟩ 9 13 h50 rfl
  let cmp := cmpr d 9 13
  have fc : Invariant u b i n cmp := fd.compare _ _
  obtain ⟨t51,last⟩ := stepNE ⟨51,by decide⟩ 54 12 h51 rfl rfl
  have next : (if cmp.pstate.z then 52 else 54) =
      (if u.mem.read64 (b.address + 24) ≠ u.mem.read64 (slotAddress b ConnAt.tableOffset i + 64) then 54 else 52) := by
    have slot := f.slot
    have arg := f.address
    simp [cmp,cmpr,cmpi,d,a,rload,mread,f.mem,g,State.readReg64,State.readReg,State.setPState,
      State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write,cmpZero] at slot arg ⊢
    simp [slot,arg,ite_not]
  rw [← next]
  refine ⟨_,?_,last,fc.setPC _⟩
  · have all := t48.append (t49.append (t50.append (t51)))
    rw [loc] at all
    simpa only [eventsAt_append,f.slot,f.address,List.cons_append,List.nil_append,
      show (0 : Word) = 0#64 from rfl, BitVec.add_zero] using all



end Quic.ConnFindODCID.ARM64

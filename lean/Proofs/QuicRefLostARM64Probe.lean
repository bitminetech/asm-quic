import Proofs.QuicRefLostARM64Compare
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def probe2Trace (p : Buffers) : List Event :=
  [⟨p.entry + 40,4,[]⟩,⟨p.entry + 44,4,[]⟩,⟨p.entry + 48,4,[]⟩]

theorem probe2 (e : Loaded l a) (h : Testing a s 40) :
    ∃ t, Steps (buffers a).entry (probe2Trace (buffers a)) s t ∧
      Testing a t (if tag a = 2 then 212 else 52) ∧ reg t 22 = 0 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 10
  have inCmp : u.pc = p.entry + 44 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 11
  have inBranch : v.pc = p.entry + 48 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨10,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨11,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨12,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 12))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~2#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 2 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 2) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare2 _
  have land (v : State) (inBranch : v.pc = p.entry + 48)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 2)) : scalar v 12 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 2 then 212 else 52)) := by
    change (program 0).evalInst (.bCond .EQ 164) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 2 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 22 0).read j = _
  simp [RegFile.read,RegFile.write,n22]

def probe1Trace (p : Buffers) : List Event :=
  [⟨p.entry + 52,4,[]⟩,⟨p.entry + 56,4,[]⟩]

private theorem land1 (b : Address) (w : UInt8) (v : State) (inBranch : v.pc = b + 56)
      (flag : ConditionHolds .NE v.pstate = decide (w ≠ 1)) : scalar v 14 =
      v.setPC (b + BitVec.ofNat 64 (if w = 1 then 60 else 120)) := by
    change (program 0).evalInst (.bCond .NE 64) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : w = 1 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]

private theorem flag1 (s : State) (w : UInt8) (arg : reg s 9 = w.toBitVec.setWidth 64) :
    ConditionHolds .NE (scalar s 13).pstate = decide (w ≠ 1) := by
  have cmpState : scalar s 13 = (s.setPState
      (AddWithCarry32 ((reg s 9).setWidth 32) (~~~1#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 1 false) s = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  rw [cmpState,arg]
  exact compare1 w

private theorem after1 (h : Testing a s 52) (dest : Nat) :
    Testing a ((scalar s 13).setPC ((buffers a).entry + BitVec.ofNat 64 dest)) dest :=
  ⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩

theorem probe1 (e : Loaded l a) (h : Testing a s 52) :
    ∃ t, Steps (buffers a).entry (probe1Trace (buffers a)) s t ∧
      Testing a t (if tag a = 1 then 60 else 120) ∧ True := by
  let p := buffers a
  have image := h.image e
  let v := scalar s 13
  have inBranch : v.pc = p.entry + 56 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨13,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := v) ⟨14,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 14)))
  rw [land1 p.entry (tag a) v inBranch (flag1 s (tag a) h.value)] at path
  exact ⟨_,path,after1 h _,trivial⟩

def probe3Trace (p : Buffers) : List Event :=
  [⟨p.entry + 120,4,[]⟩,⟨p.entry + 124,4,[]⟩,⟨p.entry + 128,4,[]⟩]

theorem probe3 (e : Loaded l a) (h : Testing a s 120) :
    ∃ t, Steps (buffers a).entry (probe3Trace (buffers a)) s t ∧
      Testing a t (if tag a = 3 then 296 else 132) ∧ reg t 10 = 128 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 30
  have inCmp : u.pc = p.entry + 124 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 31
  have inBranch : v.pc = p.entry + 128 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨30,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨31,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨32,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 32))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~3#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 3 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 3) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare3 _
  have land (v : State) (inBranch : v.pc = p.entry + 128)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 3)) : scalar v 32 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 3 then 296 else 132)) := by
    change (program 0).evalInst (.bCond .EQ 168) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 3 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 10 128).read j = _
  have n10 : j ≠ 10#5 := by intro hj; subst j; contradiction
  simp [RegFile.read,RegFile.write,n10]

def probe5Trace (p : Buffers) : List Event :=
  [⟨p.entry + 132,4,[]⟩,⟨p.entry + 136,4,[]⟩,⟨p.entry + 140,4,[]⟩]

theorem probe5 (e : Loaded l a) (h : Testing a s 132) :
    ∃ t, Steps (buffers a).entry (probe5Trace (buffers a)) s t ∧
      Testing a t (if tag a = 5 then 296 else 144) ∧ reg t 10 = 256 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 33
  have inCmp : u.pc = p.entry + 136 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 34
  have inBranch : v.pc = p.entry + 140 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨33,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨34,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨35,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 35))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~5#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 5 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 5) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare5 _
  have land (v : State) (inBranch : v.pc = p.entry + 140)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 5)) : scalar v 35 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 5 then 296 else 144)) := by
    change (program 0).evalInst (.bCond .EQ 156) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 5 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 10 256).read j = _
  have n10 : j ≠ 10#5 := by intro hj; subst j; contradiction
  simp [RegFile.read,RegFile.write,n10]

def probe6Trace (p : Buffers) : List Event :=
  [⟨p.entry + 144,4,[]⟩,⟨p.entry + 148,4,[]⟩,⟨p.entry + 152,4,[]⟩]

theorem probe6 (e : Loaded l a) (h : Testing a s 144) :
    ∃ t, Steps (buffers a).entry (probe6Trace (buffers a)) s t ∧
      Testing a t (if tag a = 6 then 296 else 156) ∧ reg t 10 = 64 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 36
  have inCmp : u.pc = p.entry + 148 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 37
  have inBranch : v.pc = p.entry + 152 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨36,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨37,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨38,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 38))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~6#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 6 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 6) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare6 _
  have land (v : State) (inBranch : v.pc = p.entry + 152)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 6)) : scalar v 38 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 6 then 296 else 156)) := by
    change (program 0).evalInst (.bCond .EQ 144) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 6 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 10 64).read j = _
  have n10 : j ≠ 10#5 := by intro hj; subst j; contradiction
  simp [RegFile.read,RegFile.write,n10]

def probe9Trace (p : Buffers) : List Event :=
  [⟨p.entry + 156,4,[]⟩,⟨p.entry + 160,4,[]⟩]

private theorem land9 (b : Address) (w : UInt8) (v : State) (inBranch : v.pc = b + 160)
      (flag : ConditionHolds .NE v.pstate = decide (w ≠ 9)) : scalar v 40 =
      v.setPC (b + BitVec.ofNat 64 (if w = 9 then 164 else 176)) := by
    change (program 0).evalInst (.bCond .NE 16) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : w = 9 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]

private theorem flag9 (s : State) (w : UInt8) (arg : reg s 9 = w.toBitVec.setWidth 64) :
    ConditionHolds .NE (scalar s 39).pstate = decide (w ≠ 9) := by
  have cmpState : scalar s 39 = (s.setPState
      (AddWithCarry32 ((reg s 9).setWidth 32) (~~~9#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 9 false) s = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  rw [cmpState,arg]
  exact compare9 w

private theorem after9 (h : Testing a s 156) (dest : Nat) :
    Testing a ((scalar s 39).setPC ((buffers a).entry + BitVec.ofNat 64 dest)) dest :=
  ⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩

theorem probe9 (e : Loaded l a) (h : Testing a s 156) :
    ∃ t, Steps (buffers a).entry (probe9Trace (buffers a)) s t ∧
      Testing a t (if tag a = 9 then 164 else 176) ∧ True := by
  let p := buffers a
  have image := h.image e
  let v := scalar s 39
  have inBranch : v.pc = p.entry + 160 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨39,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := v) ⟨40,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 40)))
  rw [land9 p.entry (tag a) v inBranch (flag9 s (tag a) h.value)] at path
  exact ⟨_,path,after9 h _,trivial⟩

def probe4Trace (p : Buffers) : List Event :=
  [⟨p.entry + 176,4,[]⟩,⟨p.entry + 180,4,[]⟩,⟨p.entry + 184,4,[]⟩]

theorem probe4 (e : Loaded l a) (h : Testing a s 176) :
    ∃ t, Steps (buffers a).entry (probe4Trace (buffers a)) s t ∧
      Testing a t (if tag a = 4 then 212 else 188) ∧ reg t 22 = 4096 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 44
  have inCmp : u.pc = p.entry + 180 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 45
  have inBranch : v.pc = p.entry + 184 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨44,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨45,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨46,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 46))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~4#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 4 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 4) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare4 _
  have land (v : State) (inBranch : v.pc = p.entry + 184)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 4)) : scalar v 46 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 4 then 212 else 188)) := by
    change (program 0).evalInst (.bCond .EQ 28) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 4 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 22 4096).read j = _
  simp [RegFile.read,RegFile.write,n22]

def probe7Trace (p : Buffers) : List Event :=
  [⟨p.entry + 188,4,[]⟩,⟨p.entry + 192,4,[]⟩,⟨p.entry + 196,4,[]⟩]

theorem probe7 (e : Loaded l a) (h : Testing a s 188) :
    ∃ t, Steps (buffers a).entry (probe7Trace (buffers a)) s t ∧
      Testing a t (if tag a = 7 then 212 else 200) ∧ reg t 22 = 512 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 47
  have inCmp : u.pc = p.entry + 192 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 48
  have inBranch : v.pc = p.entry + 196 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨47,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨48,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨49,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 49))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~7#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 7 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .EQ v.pstate = decide (tag a = 7) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare7 _
  have land (v : State) (inBranch : v.pc = p.entry + 196)
      (flag : ConditionHolds .EQ v.pstate = decide (tag a = 7)) : scalar v 49 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 7 then 212 else 200)) := by
    change (program 0).evalInst (.bCond .EQ 16) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 7 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 22 512).read j = _
  simp [RegFile.read,RegFile.write,n22]

def probe8Trace (p : Buffers) : List Event :=
  [⟨p.entry + 200,4,[]⟩,⟨p.entry + 204,4,[]⟩,⟨p.entry + 208,4,[]⟩]

theorem probe8 (e : Loaded l a) (h : Testing a s 200) :
    ∃ t, Steps (buffers a).entry (probe8Trace (buffers a)) s t ∧
      Testing a t (if tag a = 8 then 212 else 308) ∧ reg t 22 = 1024 := by
  let p := buffers a
  have image := h.image e
  let u := scalar s 50
  have inCmp : u.pc = p.entry + 204 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 51
  have inBranch : v.pc = p.entry + 208 := by
    change u.pc + 4 = _
    rw [inCmp,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨50,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨51,by decide⟩ image h.running inCmp trivial
      (scalarStep (s := v) ⟨52,by decide⟩ image h.running inBranch trivial
        (.stop (scalar v 52))))
  have cmpState : v = (u.setPState
      (AddWithCarry32 ((reg u 9).setWidth 32) (~~~8#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 8 false) u = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  have flag : ConditionHolds .NE v.pstate = decide (tag a ≠ 8) := by
    have arg : reg u 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,arg]
    exact compare8 _
  have land (v : State) (inBranch : v.pc = p.entry + 208)
      (flag : ConditionHolds .NE v.pstate = decide (tag a ≠ 8)) : scalar v 52 =
      v.setPC (p.entry + BitVec.ofNat 64 (if tag a = 8 then 212 else 308)) := by
    change (program 0).evalInst (.bCond .NE 100) v = _
    simp only [Program.evalInst,execInstWithSvc,flag]
    by_cases eq : tag a = 8 <;> simp [State.advancePC,State.setPC,inBranch,eq,BitVec.add_assoc]
  rw [land v inBranch flag,cmpState] at path
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,h.value⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j bound n19 n20 n21 n22 n23 n24 n29 n30
  rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 22 1024).read j = _
  simp [RegFile.read,RegFile.write,n22]

end Quic.RefLost.ARM64

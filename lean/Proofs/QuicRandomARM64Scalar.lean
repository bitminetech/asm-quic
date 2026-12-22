import Expected.QuicRandomARM64Entry
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

set_option linter.unusedSimpArgs false


local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,Quic.HeapFree.ARM64.reg,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))


def op7 (s : State) : State :=
  {s with sp := s.sp-96, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 96 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 0), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr .x0 .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 1), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr .x1 .LSL 0) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op10 (s : State) : State :=
  if (reg s 21 == 0#64) then {s with pc := s.pc+192} else {s with pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 21) 192) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 9 64, pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 64 0) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 9 24, pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 24 0) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 9 40, pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 40 0) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op21 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 27+256)), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) (h : s.mem.canRead (reg s 27+256) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 256)) s = op21 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at h
  evaluateScalar op21
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op23 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9+1), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op23 s := by
  evaluateScalar op23
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op24 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 27+256) (reg s 9), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) (h : s.mem.canWrite (reg s 27+256) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 27) 256)) s = op24 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at h
  evaluateScalar op24
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op25 (s : State) : State :=
  {s with regs := s.regs.write 0 s.sp, pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op25 s := by
  evaluateScalar op25
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+64), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 .sp 64 false) s = op26 s := by
  evaluateScalar op26
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op27 (delta : Address) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+delta}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.bl delta) s = op27 delta s := by
  evaluateScalar op27
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op28 (s : State) : State :=
  {s with regs := s.regs.write 2 (32), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ .x2 32 0) s = op28 s := by
  evaluateScalar op28
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op29 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 2)) true).2, pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) .x2 .LSL 0) s = op29 s := by
  evaluateScalar op29
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op30 (s : State) : State :=
  {s with regs := s.regs.write 2 (if ConditionHolds .CC s.pstate then reg s 21 else reg s 2), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL .x2 (.gpr 21) .x2 .CC) s = op30 s := by
  evaluateScalar op30
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op31 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 21-reg s 2), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 21) (.gpr 21) .x2 .LSL 0) s = op31 s := by
  evaluateScalar op31
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op32 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = op32 s := by
  evaluateScalar op32
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op33 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+64), pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 .sp 64 false) s = op33 s := by
  evaluateScalar op33
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op34 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 2), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+192) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 192)) s = op34 s := by
  evaluateScalar op34
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op35 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) s = op35 s := by
  evaluateScalar op35
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op36 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+200) (reg s 2), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+200) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 200)) s = op36 s := by
  evaluateScalar op36
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op37 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op37 s := by
  evaluateScalar op37
  all_goals try rfl

def op38 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op38 s := by
  evaluateScalar op38
  all_goals try rfl

def op39 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op39 s := by
  evaluateScalar op39
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op40 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+192), pc := s.pc+4}

theorem op40_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x2 .sp 192 false) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-868)}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-868)) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op42 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+200)), pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canRead (s.sp+200) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 200)) s = op42 s := by
  evaluateScalar op42
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op43 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op44 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+192)), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canRead (s.sp+192) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x2 (.Offset .sp 192)) s = op44 s := by
  evaluateScalar op44
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op45 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op45 s := by
  evaluateScalar op45
  all_goals try rfl

def op46 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op46 s := by
  evaluateScalar op46
  all_goals try rfl

def op47 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State)
    (h : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op47 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op47
  all_goals try rfl

def op48 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+8), mem := s.mem.write64 (reg s 0) (reg s 3), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op48 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op48
  all_goals try rfl

def op49 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op49 s := by
  evaluateScalar op49
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551607#64)]
  rfl

def op50 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op50_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op50 s := by
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  if (reg s 2 == 0#64) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op51 s := by
  evaluateScalar op51
  all_goals try rfl

def op52 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State) (h : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false .x3 (.PostIndex .x1 1)) s = op52 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at h
  evaluateScalar op52
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op53 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), regs := s.regs.write 0 (reg s 0+1), pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State) (h : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 .x3 (.PostIndex .x0 1)) s = op53 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at h
  evaluateScalar op53
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-1), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .x2 .x2 1 false) s = op54 s := by
  evaluateScalar op54
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def op55 (s : State) : State :=
  {s with pc := s.pc+(-16)}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-16)) s = op55 s := by
  evaluateScalar op55
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op56 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 0), pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr .x0 .LSL 0) s = op56 s := by
  evaluateScalar op56
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op57 (s : State) : State :=
  {s with pc := s.pc+(-188)}

theorem op57_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-188)) s = op57 s := by
  evaluateScalar op57
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op58 (s : State) : State :=
  {s with sp := s.sp+96, pc := s.pc+4}

theorem op58_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 96 false) s = op58 s := by
  evaluateScalar op58
  all_goals try rfl
  all_goals simp [key,State.readReg64,BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def putWord (s : State) (o : Address) :=
  {s with mem := s.mem.write64 (s.sp + o) (reg s 9), pc := s.pc+4}

theorem putWord_eq (pr : Program) (s : State) (o : Address) (al : s.spAligned = true)
    (can : s.mem.canWrite (s.sp + o) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp o)) s = putWord s o := by
  evaluateScalar putWord
  all_goals try rfl

def getPair (s : State) (p : Address) :=
  {s with regs := (s.regs.write 9 (s.mem.read64 p)).write 10 (s.mem.read64 (p+8)), pc := s.pc+4}

theorem getPair_eq (pr : Program) (s : State) (r : BitVec 5) (o p : Address)
    (eq : s.readReg64 (.gpr r) + o = p)
    (lo : s.mem.canRead p 8 = true) (hi : s.mem.canRead (p+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr r) o)) s = getPair s p := by
  subst p
  change (if !(s.mem.canRead (s.readReg64 (.gpr r) + o) 8 && s.mem.canRead (s.readReg64 (.gpr r) + o + 8) 8) then _ else _) = _
  rw [lo,hi]
  rfl

def putPair (s : State) (o : Address) :=
  {s with mem := (s.mem.write64 (s.sp + o) (reg s 9)).write64 (s.sp + o + 8) (reg s 10), pc := s.pc+4}

theorem putPair_eq (pr : Program) (s : State) (o : Address) (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + o) 8 = true) (hi : s.mem.canWrite (s.sp + o + 8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp o)) s = putPair s o := by
  change (if !s.spAligned then _ else _) = _
  rw [al]
  change (if !(s.mem.canWrite (s.sp + o) 8 && s.mem.canWrite (s.sp + o + 8) 8) then _ else _) = _
  rw [lo,hi]
  rfl

end Quic.Random.ARM64

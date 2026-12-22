import Expected.QuicPeerIDOkARM64Entry
namespace Quic.PeerIDOk.ARM64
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


def op0 (s : State) : State :=
  {s with sp := s.sp-144, mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-144) 8 = true)
    (h2 : s.mem.canWrite (s.sp-144+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) s = op0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op0
  all_goals try rfl

def op7 (s : State) : State :=
  {s with sp := s.sp-208, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 208 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 20+312)), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State)
    (grant : s.mem.canRead (reg s 20+312) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 20) 312)) s = op8 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at grant
  evaluateScalar op8
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op9 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~42#64) true).2, pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 21) 42 false) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl

def op10 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+120} else {s with pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 120) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+158) (0), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+158) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset .sp 158)) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op12 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+159) ((reg s 21).setWidth 8), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+159) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 21) (.Offset .sp 159)) s = op12 s := by
  evaluateScalar op12
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op13 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+160), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x0 .sp 160 false) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op14 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+320), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 (.gpr 20) 320 false) s = op14 s := by
  evaluateScalar op14
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op15 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR .x2 .xzr (.gpr 21) .LSL 0) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

def op16 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+304) (reg s 2), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+304) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 304)) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op17 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) s = op17 s := by
  evaluateScalar op17
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op18 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+312) (reg s 2), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+312) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 312)) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op19 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op19 s := by
  evaluateScalar op19
  all_goals try rfl

def op20 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op20 s := by
  evaluateScalar op20
  all_goals try rfl

def op21 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op21 s := by
  evaluateScalar op21
  all_goals try rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+304), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x2 .sp 304 false) s = op22 s := by
  evaluateScalar op22
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op23 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-10588)}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-10588)) s = op23 s := by
  evaluateScalar op23
  all_goals try rfl

def op24 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+312)), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canRead (s.sp+312) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 312)) s = op24 s := by
  evaluateScalar op24
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op25 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op25 s := by
  evaluateScalar op25
  all_goals try rfl

def op38 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 21+2), pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) (.gpr 21) 2 false) s = op38 s := by
  evaluateScalar op38
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op39 (s : State) : State :=
  {s with pc := s.pc+168}

theorem op39_eq (pr : Program) (s : State) :
    pr.evalInst (.b 168) s = op39 s := by
  evaluateScalar op39
  all_goals try rfl

def op40 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 21), pc := s.pc+4}

theorem op40_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset .sp 16)) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op41 (s : State) : State :=
  {s with regs := s.regs.write 17 (152), pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 152 0) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl

def op42 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 16)), pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op42 s := by
  evaluateScalar op42
  all_goals try rfl

def op43 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 32)), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl

def op44 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 48)), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op44 s := by
  evaluateScalar op44
  all_goals try rfl

def op45 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 17), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 0)) s = op45 s := by
  evaluateScalar op45
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op46 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op46 s := by
  evaluateScalar op46
  all_goals try rfl

def op47 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 17), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 8)) s = op47 s := by
  evaluateScalar op47
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op48 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+24), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x0 .sp 24 false) s = op48 s := by
  evaluateScalar op48
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op49 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+320), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 (.gpr 20) 320 false) s = op49 s := by
  evaluateScalar op49
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op50 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR .x2 .xzr (.gpr 21) .LSL 0) s = op50 s := by
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+304) (reg s 2), pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+304) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 304)) s = op51 s := by
  evaluateScalar op51
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op52 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) s = op52 s := by
  evaluateScalar op52
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op53 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+312) (reg s 2), pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+312) 8 = true) :
    pr.evalInst (.str .X64 .x2 (.Offset .sp 312)) s = op53 s := by
  evaluateScalar op53
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op54 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op54 s := by
  evaluateScalar op54
  all_goals try rfl

def op55 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op55 s := by
  evaluateScalar op55
  all_goals try rfl

def op56 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op56 s := by
  evaluateScalar op56
  all_goals try rfl

def op57 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+304), pc := s.pc+4}

theorem op57_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x2 .sp 304 false) s = op57 s := by
  evaluateScalar op57
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op58 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-10728)}

theorem op58_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-10728)) s = op58 s := by
  evaluateScalar op58
  all_goals try rfl

def op59 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+312)), pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canRead (s.sp+312) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 312)) s = op59 s := by
  evaluateScalar op59
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op60 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op60_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op60 s := by
  evaluateScalar op60
  all_goals try rfl

def op73 (s : State) : State :=
  {s with regs := s.regs.write 9 (18), pc := s.pc+4}

theorem op73_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 18 0) s = op73 s := by
  evaluateScalar op73
  all_goals try rfl

def op74 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+158) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op74_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+158) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 158)) s = op74 s := by
  evaluateScalar op74
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op75 (s : State) : State :=
  {s with regs := s.regs.write 9 (32), pc := s.pc+4}

theorem op75_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 32 0) s = op75 s := by
  evaluateScalar op75
  all_goals try rfl

def op76 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+159) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op76_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+159) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 159)) s = op76 s := by
  evaluateScalar op76
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op77 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp), pc := s.pc+4}

theorem op77_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x0 .sp 0 false) s = op77 s := by
  evaluateScalar op77
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op78 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+160), pc := s.pc+4}

theorem op78_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 .sp 160 false) s = op78 s := by
  evaluateScalar op78
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op79 (delta : Address) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+delta}

theorem op79_eq (pr : Program) (delta : Address) (s : State) :
    pr.evalInst (.bl delta) s = op79 delta s := by
  evaluateScalar op79
  all_goals try rfl

def op80 (s : State) : State :=
  {s with regs := s.regs.write 22 (34), pc := s.pc+4}

theorem op80_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 22) 34 0) s = op80 s := by
  evaluateScalar op80
  all_goals try rfl

def op81 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+158), pc := s.pc+4}

theorem op81_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x0 .sp 158 false) s = op81 s := by
  evaluateScalar op81
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op82 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 22), pc := s.pc+4}

theorem op82_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR .x1 .xzr (.gpr 22) .LSL 0) s = op82 s := by
  evaluateScalar op82
  all_goals try rfl

def op83 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 20+656), pc := s.pc+4}

theorem op83_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x2 (.gpr 20) 656 false) s = op83 s := by
  evaluateScalar op83
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op84 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.mem.read64 (reg s 20+648)), pc := s.pc+4}

theorem op84_eq (pr : Program) (s : State)
    (grant : s.mem.canRead (reg s 20+648) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x3 (.Offset (.gpr 20) 648)) s = op84 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at grant
  evaluateScalar op84
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op85 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+320) (reg s 1)).write64 (s.sp+320+8) (reg s 3), pc := s.pc+4}

theorem op85_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canWrite (s.sp+320) 8 = true)
    (second : s.mem.canWrite (s.sp+320+8) 8 = true) :
    pr.evalInst (.stp .W64 .x1 .x3 (.Offset .sp 320)) s = op85 s := by
  evaluateScalar op85
  all_goals try rfl
  all_goals rintro (bad|bad)
  · exact False.elim (Bool.false_ne_true (bad.symm.trans grant))
  · exact False.elim (Bool.false_ne_true (bad.symm.trans second))

def op86 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+320), pc := s.pc+4}

theorem op86_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x1 .sp 320 false) s = op86 s := by
  evaluateScalar op86
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op87 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp+328), pc := s.pc+4}

theorem op87_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x3 .sp 328 false) s = op87 s := by
  evaluateScalar op87
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op88 (s : State) : State :=
  {s with regs := s.regs.write 4 (s.sp+336), pc := s.pc+4}

theorem op88_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .x4 .sp 336 false) s = op88 s := by
  evaluateScalar op88
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op89 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2532)}

theorem op89_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2532)) s = op89 s := by
  evaluateScalar op89
  all_goals try rfl

def op90 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+336)), pc := s.pc+4}

theorem op90_eq (pr : Program) (s : State)
    (al : s.spAligned = true) (grant : s.mem.canRead (s.sp+336) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 336)) s = op90 s := by
  evaluateScalar op90
  all_goals try rfl
  all_goals exact fun bad => False.elim (Bool.false_ne_true (bad.symm.trans grant))

def op91 (s : State) : State :=
  {s with sp := s.sp+208, pc := s.pc+4}

theorem op91_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 208 false) s = op91 s := by
  evaluateScalar op91
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

end Quic.PeerIDOk.ARM64

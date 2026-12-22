import Proofs.QuicKeyUpdateARM64Decode

namespace Quic.KeyUpdate.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,Quic.HeapFree.ARM64.reg,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

private theorem leftComm (x y z : BitVec 64) : x + (y + z) = y + (x + z) := by ac_rfl

theorem dec0 : Arm64.decode words[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := by
  rw [show words[0]! = 0xa9b97bfd by decide +kernel]
  rfl

def op0 (s : State) : State :=
  {s with sp := s.sp-112, mem := (s.mem.write64 (s.sp-112) (reg s 29)).write64 (s.sp-112+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-112) 8 = true)
    (h2 : s.mem.canWrite (s.sp-112+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) s = op0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op0
  all_goals try rfl

theorem dec1 : Arm64.decode words[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show words[1]! = 0x910003fd by decide +kernel]
  rfl

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp+0), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  evaluateScalar op1
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec2 : Arm64.decode words[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[2]! = 0xa90153f3 by decide +kernel]
  rfl

def op2 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem op2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op2 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op2
  all_goals try rfl

theorem dec3 : Arm64.decode words[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[3]! = 0xa9025bf5 by decide +kernel]
  rfl

def op3 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem op3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op3
  all_goals try rfl

theorem dec4 : Arm64.decode words[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[4]! = 0xa90363f7 by decide +kernel]
  rfl

def op4 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem op4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op4
  all_goals try rfl

theorem dec5 : Arm64.decode words[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[5]! = 0xa9046bf9 by decide +kernel]
  rfl

def op5 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem op5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op5
  all_goals try rfl

theorem dec6 : Arm64.decode words[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[6]! = 0xa90573fb by decide +kernel]
  rfl

def op6 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem op6_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op6 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op6
  all_goals try rfl

theorem dec7 : Arm64.decode words[7]! = some (.addSubImm .W64 .SUB .sp .sp 32 false) := by
  rw [show words[7]! = 0xd10083ff by decide +kernel]
  rfl

def op7 (s : State) : State :=
  {s with sp := s.sp-32, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 32 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

theorem dec8 : Arm64.decode words[8]! = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 1336 false) := by
  rw [show words[8]! = 0x9114e275 by decide +kernel]
  rfl

def op8 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 19+1336), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 1336 false) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec9 : Arm64.decode words[9]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 1944 false) := by
  rw [show words[9]! = 0x911e6260 by decide +kernel]
  rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19+1944), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 1944 false) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec10 : Arm64.decode words[10]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 272 false) := by
  rw [show words[10]! = 0x910442a1 by decide +kernel]
  rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 21+272), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 272 false) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec11 : Arm64.decode words[11]! = some (.moveWide .W64 .MOVZ (.gpr 2) 48 0) := by
  rw [show words[11]! = 0xd2800602 by decide +kernel]
  rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 2 (48), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 48 0) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl

theorem dec12 : Arm64.decode words[12]! = some (.str .X64 (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[12]! = 0xf90043e2 by decide +kernel]
  rfl

def op12 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+128) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+128) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 128)) s = op12 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op12
  all_goals try rfl

theorem dec13 : Arm64.decode words[13]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[13]! = 0x8b020002 by decide +kernel]
  rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

theorem dec14 : Arm64.decode words[14]! = some (.str .X64 (.gpr 2) (.Offset .sp 136)) := by
  rw [show words[14]! = 0xf90047e2 by decide +kernel]
  rfl

def op14 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+136) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+136) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 136)) s = op14 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op14
  all_goals try rfl

theorem dec15 : Arm64.decode words[15]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[15]! = 0xaa010002 by decide +kernel]
  rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

theorem dec16 : Arm64.decode words[16]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[16]! = 0xf240085f by decide +kernel]
  rfl

def op16 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl

theorem dec17 : Arm64.decode words[17]! = some (.bCond .NE 20) := by
  rw [show words[17]! = 0x540000a1 by decide +kernel]
  rfl

def op17 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(20)} else {s with pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op17 s := by
  evaluateScalar op17
  all_goals try rfl

theorem dec18 : Arm64.decode words[18]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := by
  rw [show words[18]! = 0x910203e2 by decide +kernel]
  rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+128), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec19 : Arm64.decode words[19]! = some (.bl (-21260)) := by
  rw [show words[19]! = 0x97ffeb3d by decide +kernel]
  rfl

def op19 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-21260)}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-21260)) s = op19 s := by
  evaluateScalar op19
  all_goals try rfl

theorem dec20 : Arm64.decode words[20]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) := by
  rw [show words[20]! = 0xf94047e0 by decide +kernel]
  rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+136)).setWidth 64), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) s = op20 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op20
  all_goals try rfl

theorem dec21 : Arm64.decode words[21]! = some (.b 52) := by
  rw [show words[21]! = 0x1400000d by decide +kernel]
  rfl

def op21 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op21 s := by
  evaluateScalar op21
  all_goals try rfl

theorem dec22 : Arm64.decode words[22]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[22]! = 0xf94043e2 by decide +kernel]
  rfl

theorem dec23 : Arm64.decode words[23]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[23]! = 0xf100205f by decide +kernel]
  rfl

theorem dec24 : Arm64.decode words[24]! = some (.bCond .CC 20) := by
  rw [show words[24]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec25 : Arm64.decode words[25]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[25]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec26 : Arm64.decode words[26]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[26]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec27 : Arm64.decode words[27]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[27]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec28 : Arm64.decode words[28]! = some (.b (-20)) := by
  rw [show words[28]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec29 : Arm64.decode words[29]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[29]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec30 : Arm64.decode words[30]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[30]! = 0x38401423 by decide +kernel]
  rfl

theorem dec31 : Arm64.decode words[31]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[31]! = 0x38001403 by decide +kernel]
  rfl

theorem dec32 : Arm64.decode words[32]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[32]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec33 : Arm64.decode words[33]! = some (.b (-16)) := by
  rw [show words[33]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec34 : Arm64.decode words[34]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 21) 272 false) := by
  rw [show words[34]! = 0x910442a0 by decide +kernel]
  rfl

def op34 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 21+272), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 21) 272 false) s = op34 s := by
  evaluateScalar op34
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec35 : Arm64.decode words[35]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 1896 false) := by
  rw [show words[35]! = 0x911da261 by decide +kernel]
  rfl

def op35 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19+1896), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 1896 false) s = op35 s := by
  evaluateScalar op35
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec36 : Arm64.decode words[36]! = some (.moveWide .W64 .MOVZ (.gpr 2) 48 0) := by
  rw [show words[36]! = 0xd2800602 by decide +kernel]
  rfl

def op36 (s : State) : State :=
  {s with regs := s.regs.write 2 (48), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 48 0) s = op36 s := by
  evaluateScalar op36
  all_goals try rfl

theorem dec37 : Arm64.decode words[37]! = some (.str .X64 (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[37]! = 0xf90043e2 by decide +kernel]
  rfl

def op37 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+128) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+128) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 128)) s = op37 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op37
  all_goals try rfl

theorem dec38 : Arm64.decode words[38]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[38]! = 0x8b020002 by decide +kernel]
  rfl

def op38 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op38 s := by
  evaluateScalar op38
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

theorem dec39 : Arm64.decode words[39]! = some (.str .X64 (.gpr 2) (.Offset .sp 136)) := by
  rw [show words[39]! = 0xf90047e2 by decide +kernel]
  rfl

def op39 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+136) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+136) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 136)) s = op39 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op39
  all_goals try rfl

theorem dec40 : Arm64.decode words[40]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[40]! = 0xaa010002 by decide +kernel]
  rfl

def op40 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op40_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl

theorem dec41 : Arm64.decode words[41]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[41]! = 0xf240085f by decide +kernel]
  rfl

def op41 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl

theorem dec42 : Arm64.decode words[42]! = some (.bCond .NE 20) := by
  rw [show words[42]! = 0x540000a1 by decide +kernel]
  rfl

def op42 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(20)} else {s with pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op42 s := by
  evaluateScalar op42
  all_goals try rfl

theorem dec43 : Arm64.decode words[43]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := by
  rw [show words[43]! = 0x910203e2 by decide +kernel]
  rfl

def op43 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+128), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec44 : Arm64.decode words[44]! = some (.bl (-21360)) := by
  rw [show words[44]! = 0x97ffeb24 by decide +kernel]
  rfl

def op44 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-21360)}

theorem op44_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-21360)) s = op44 s := by
  evaluateScalar op44
  all_goals try rfl

theorem dec45 : Arm64.decode words[45]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) := by
  rw [show words[45]! = 0xf94047e0 by decide +kernel]
  rfl

def op45 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+136)).setWidth 64), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) s = op45 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op45
  all_goals try rfl

theorem dec46 : Arm64.decode words[46]! = some (.b 52) := by
  rw [show words[46]! = 0x1400000d by decide +kernel]
  rfl

def op46 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op46 s := by
  evaluateScalar op46
  all_goals try rfl

theorem dec47 : Arm64.decode words[47]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[47]! = 0xf94043e2 by decide +kernel]
  rfl

theorem dec48 : Arm64.decode words[48]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[48]! = 0xf100205f by decide +kernel]
  rfl

theorem dec49 : Arm64.decode words[49]! = some (.bCond .CC 20) := by
  rw [show words[49]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec50 : Arm64.decode words[50]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[50]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec51 : Arm64.decode words[51]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[51]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec52 : Arm64.decode words[52]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[52]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec53 : Arm64.decode words[53]! = some (.b (-20)) := by
  rw [show words[53]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec54 : Arm64.decode words[54]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[54]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec55 : Arm64.decode words[55]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[55]! = 0x38401423 by decide +kernel]
  rfl

theorem dec56 : Arm64.decode words[56]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[56]! = 0x38001403 by decide +kernel]
  rfl

theorem dec57 : Arm64.decode words[57]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[57]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec58 : Arm64.decode words[58]! = some (.b (-16)) := by
  rw [show words[58]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec59 : Arm64.decode words[59]! = some (.moveWide .W64 .MOVZ (.gpr 22) 0 0) := by
  rw [show words[59]! = 0xd2800016 by decide +kernel]
  rfl

def op59 (s : State) : State :=
  {s with regs := s.regs.write 22 (0), pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 22) 0 0) s = op59 s := by
  evaluateScalar op59
  all_goals try rfl

theorem dec60 : Arm64.decode words[60]! = some (.addSubImm .W64 .ADD (.gpr 23) (.gpr 19) 1832 false) := by
  rw [show words[60]! = 0x911ca277 by decide +kernel]
  rfl

def op60 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 19+1832), pc := s.pc+4}

theorem op60_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 19) 1832 false) s = op60 s := by
  evaluateScalar op60
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec61 : Arm64.decode words[61]! = some (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 22) .LSL 5) := by
  rw [show words[61]! = 0x8b1616f7 by decide +kernel]
  rfl

def op61 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 23 + (reg s 22 <<< 5)), pc := s.pc+4}

theorem op61_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 22) .LSL 5) s = op61 s := by
  evaluateScalar op61
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

theorem dec62 : Arm64.decode words[62]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) := by
  rw [show words[62]! = 0xaa1703e0 by decide +kernel]
  rfl

def op62 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 23), pc := s.pc+4}

theorem op62_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) s = op62 s := by
  evaluateScalar op62
  all_goals try rfl

theorem dec63 : Arm64.decode words[63]! = some (.adr false (.gpr 1) 16947) := by
  rw [show words[63]! = 0x70021181 by decide +kernel]
  rfl

def op63 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+16947), pc := s.pc+4}

theorem op63_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 16947) s = op63 s := by
  evaluateScalar op63
  all_goals try rfl

theorem dec64 : Arm64.decode words[64]! = some (.moveWide .W64 .MOVZ (.gpr 2) 7 0) := by
  rw [show words[64]! = 0xd28000e2 by decide +kernel]
  rfl

def op64 (s : State) : State :=
  {s with regs := s.regs.write 2 (7), pc := s.pc+4}

theorem op64_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 7 0) s = op64 s := by
  evaluateScalar op64
  all_goals try rfl

theorem dec65 : Arm64.decode words[65]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show words[65]! = 0xd2800003 by decide +kernel]
  rfl

def op65 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op65_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op65 s := by
  evaluateScalar op65
  all_goals try rfl

theorem dec66 : Arm64.decode words[66]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show words[66]! = 0xd2800004 by decide +kernel]
  rfl

def op66 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op66_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op66 s := by
  evaluateScalar op66
  all_goals try rfl

theorem dec67 : Arm64.decode words[67]! = some (.moveWide .W64 .MOVZ (.gpr 5) 32 0) := by
  rw [show words[67]! = 0xd2800405 by decide +kernel]
  rfl

def op67 (s : State) : State :=
  {s with regs := s.regs.write 5 (32), pc := s.pc+4}

theorem op67_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 32 0) s = op67 s := by
  evaluateScalar op67
  all_goals try rfl

theorem dec68 : Arm64.decode words[68]! = some (.addSubImm .W64 .ADD (.gpr 6) .sp 0 false) := by
  rw [show words[68]! = 0x910003e6 by decide +kernel]
  rfl

def op68 (s : State) : State :=
  {s with regs := s.regs.write 6 (s.sp+0), pc := s.pc+4}

theorem op68_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) .sp 0 false) s = op68 s := by
  evaluateScalar op68
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec69 : Arm64.decode words[69]! = some (.bl (-18932)) := by
  rw [show words[69]! = 0x97ffed83 by decide +kernel]
  rfl

def op69 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-18932)}

theorem op69_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-18932)) s = op69 s := by
  evaluateScalar op69
  all_goals try rfl

theorem dec70 : Arm64.decode words[70]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) := by
  rw [show words[70]! = 0xaa1703e0 by decide +kernel]
  rfl

def op70 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 23), pc := s.pc+4}

theorem op70_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) s = op70 s := by
  evaluateScalar op70
  all_goals try rfl

theorem dec71 : Arm64.decode words[71]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) := by
  rw [show words[71]! = 0x910003e1 by decide +kernel]
  rfl

def op71 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+0), pc := s.pc+4}

theorem op71_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = op71 s := by
  evaluateScalar op71
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec72 : Arm64.decode words[72]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show words[72]! = 0xd2800402 by decide +kernel]
  rfl

def op72 (s : State) : State :=
  {s with regs := s.regs.write 2 (32), pc := s.pc+4}

theorem op72_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 32 0) s = op72 s := by
  evaluateScalar op72
  all_goals try rfl

theorem dec73 : Arm64.decode words[73]! = some (.str .X64 (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[73]! = 0xf90043e2 by decide +kernel]
  rfl

def op73 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+128) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op73_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+128) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 128)) s = op73 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op73
  all_goals try rfl

theorem dec74 : Arm64.decode words[74]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[74]! = 0x8b020002 by decide +kernel]
  rfl

def op74 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op74_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op74 s := by
  evaluateScalar op74
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

theorem dec75 : Arm64.decode words[75]! = some (.str .X64 (.gpr 2) (.Offset .sp 136)) := by
  rw [show words[75]! = 0xf90047e2 by decide +kernel]
  rfl

def op75 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+136) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op75_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+136) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 136)) s = op75 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op75
  all_goals try rfl

theorem dec76 : Arm64.decode words[76]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[76]! = 0xaa010002 by decide +kernel]
  rfl

def op76 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op76_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op76 s := by
  evaluateScalar op76
  all_goals try rfl

theorem dec77 : Arm64.decode words[77]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[77]! = 0xf240085f by decide +kernel]
  rfl

def op77 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op77_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op77 s := by
  evaluateScalar op77
  all_goals try rfl

theorem dec78 : Arm64.decode words[78]! = some (.bCond .NE 20) := by
  rw [show words[78]! = 0x540000a1 by decide +kernel]
  rfl

def op78 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(20)} else {s with pc := s.pc+4}

theorem op78_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op78 s := by
  evaluateScalar op78
  all_goals try rfl

theorem dec79 : Arm64.decode words[79]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) := by
  rw [show words[79]! = 0x910203e2 by decide +kernel]
  rfl

def op79 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+128), pc := s.pc+4}

theorem op79_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) s = op79 s := by
  evaluateScalar op79
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec80 : Arm64.decode words[80]! = some (.bl (-21504)) := by
  rw [show words[80]! = 0x97ffeb00 by decide +kernel]
  rfl

def op80 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-21504)}

theorem op80_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-21504)) s = op80 s := by
  evaluateScalar op80
  all_goals try rfl

theorem dec81 : Arm64.decode words[81]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) := by
  rw [show words[81]! = 0xf94047e0 by decide +kernel]
  rfl

def op81 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+136)).setWidth 64), pc := s.pc+4}

theorem op81_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 136)) s = op81 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op81
  all_goals try rfl

theorem dec82 : Arm64.decode words[82]! = some (.b 52) := by
  rw [show words[82]! = 0x1400000d by decide +kernel]
  rfl

def op82 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op82_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op82 s := by
  evaluateScalar op82
  all_goals try rfl

theorem dec83 : Arm64.decode words[83]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) := by
  rw [show words[83]! = 0xf94043e2 by decide +kernel]
  rfl

theorem dec84 : Arm64.decode words[84]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[84]! = 0xf100205f by decide +kernel]
  rfl

theorem dec85 : Arm64.decode words[85]! = some (.bCond .CC 20) := by
  rw [show words[85]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec86 : Arm64.decode words[86]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[86]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec87 : Arm64.decode words[87]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[87]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec88 : Arm64.decode words[88]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[88]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec89 : Arm64.decode words[89]! = some (.b (-20)) := by
  rw [show words[89]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec90 : Arm64.decode words[90]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[90]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec91 : Arm64.decode words[91]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[91]! = 0x38401423 by decide +kernel]
  rfl

theorem dec92 : Arm64.decode words[92]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[92]! = 0x38001403 by decide +kernel]
  rfl

theorem dec93 : Arm64.decode words[93]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[93]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec94 : Arm64.decode words[94]! = some (.b (-16)) := by
  rw [show words[94]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec95 : Arm64.decode words[95]! = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) := by
  rw [show words[95]! = 0x910006d6 by decide +kernel]
  rfl

def op95 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 22+1), pc := s.pc+4}

theorem op95_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) s = op95 s := by
  evaluateScalar op95
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec96 : Arm64.decode words[96]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 22) 2 false) := by
  rw [show words[96]! = 0xf1000adf by decide +kernel]
  rfl

def op96 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~2#64) true).2, pc := s.pc+4}

theorem op96_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 22) 2 false) s = op96 s := by
  evaluateScalar op96
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec97 : Arm64.decode words[97]! = some (.bCond .CC (-148)) := by
  rw [show words[97]! = 0x54fffb63 by decide +kernel]
  rfl

def op97 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-148)} else {s with pc := s.pc+4}

theorem op97_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-148)) s = op97 s := by
  evaluateScalar op97
  all_goals try rfl

theorem dec98 : Arm64.decode words[98]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) := by
  rw [show words[98]! = 0xf9400a69 by decide +kernel]
  rfl

def op98 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 19+16)).setWidth 64), pc := s.pc+4}

theorem op98_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) s = op98 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op98
  all_goals try rfl

theorem dec99 : Arm64.decode words[99]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 1832 false) := by
  rw [show words[99]! = 0x911ca260 by decide +kernel]
  rfl

def op99 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19+1832), pc := s.pc+4}

theorem op99_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 1832 false) s = op99 s := by
  evaluateScalar op99
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec100 : Arm64.decode words[100]! = some (.addSubImm .W64 .ADD (.gpr 10) (.gpr 0) 32 false) := by
  rw [show words[100]! = 0x9100800a by decide +kernel]
  rfl

def op100 (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 0+32), pc := s.pc+4}

theorem op100_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 10) (.gpr 0) 32 false) s = op100 s := by
  evaluateScalar op100
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec101 : Arm64.decode words[101]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) := by
  rw [show words[101]! = 0xf100013f by decide +kernel]
  rfl

def op101 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~0#64) true).2, pc := s.pc+4}

theorem op101_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) s = op101 s := by
  evaluateScalar op101
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec102 : Arm64.decode words[102]! = some (.condSelect .W64 .CSEL (.gpr 0) (.gpr 0) (.gpr 10) .EQ) := by
  rw [show words[102]! = 0x9a8a0000 by decide +kernel]
  rfl

def op102 (s : State) : State :=
  {s with regs := s.regs.write 0 (if ConditionHolds .EQ s.pstate then reg s 0 else reg s 10), pc := s.pc+4}

theorem op102_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 0) (.gpr 0) (.gpr 10) .EQ) s = op102 s := by
  evaluateScalar op102
  all_goals try rfl

theorem dec103 : Arm64.decode words[103]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) := by
  rw [show words[103]! = 0x910003e1 by decide +kernel]
  rfl

def op103 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+0), pc := s.pc+4}

theorem op103_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = op103 s := by
  evaluateScalar op103
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec104 : Arm64.decode words[104]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 352)) := by
  rw [show words[104]! = 0xa9562aa9 by decide +kernel]
  rfl

def op104 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 21+352))).write 10 (s.mem.read64 (reg s 21+352+8)), pc := s.pc+4}

theorem op104_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+352) 8 = true)
    (h1 : s.mem.canRead (reg s 21+352+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 352)) s = op104 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op104
  all_goals try rfl

theorem dec105 : Arm64.decode words[105]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 0)) := by
  rw [show words[105]! = 0xa9002be9 by decide +kernel]
  rfl

def op105 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp) (reg s 9)).write64 (s.sp+8) (reg s 10), pc := s.pc+4}

theorem op105_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 0)) s = op105 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op105
  all_goals try rfl

theorem dec106 : Arm64.decode words[106]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) := by
  rw [show words[106]! = 0xaa1503e1 by decide +kernel]
  rfl

def op106 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 21), pc := s.pc+4}

theorem op106_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) s = op106 s := by
  evaluateScalar op106
  all_goals try rfl

theorem dec107 : Arm64.decode words[107]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 320 false) := by
  rw [show words[107]! = 0x91050021 by decide +kernel]
  rfl

def op107 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1+320), pc := s.pc+4}

theorem op107_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 320 false) s = op107 s := by
  evaluateScalar op107
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec108 : Arm64.decode words[108]! = some (.bl (-18512)) := by
  rw [show words[108]! = 0x97ffedec by decide +kernel]
  rfl

def op108 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-18512)}

theorem op108_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-18512)) s = op108 s := by
  evaluateScalar op108
  all_goals try rfl

theorem dec109 : Arm64.decode words[109]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 0)) := by
  rw [show words[109]! = 0xa9402be9 by decide +kernel]
  rfl

def op109 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp))).write 10 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op109_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 0)) s = op109 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op109
  all_goals try rfl

theorem dec110 : Arm64.decode words[110]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 352)) := by
  rw [show words[110]! = 0xa9162aa9 by decide +kernel]
  rfl

def op110 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 21+352) (reg s 9)).write64 (reg s 21+352+8) (reg s 10), pc := s.pc+4}

theorem op110_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+352) 8 = true)
    (h1 : s.mem.canWrite (reg s 21+352+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 352)) s = op110 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op110
  all_goals try rfl

theorem dec111 : Arm64.decode words[111]! = some (.bl (-588)) := by
  rw [show words[111]! = 0x97ffff6d by decide +kernel]
  rfl

def op111 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-588)}

theorem op111_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-588)) s = op111 s := by
  evaluateScalar op111
  all_goals try rfl

theorem dec112 : Arm64.decode words[112]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 1992)) := by
  rw [show words[112]! = 0xf943e669 by decide +kernel]
  rfl

def op112 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 19+1992)).setWidth 64), pc := s.pc+4}

theorem op112_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+1992) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 1992)) s = op112 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op112
  all_goals try rfl

theorem dec113 : Arm64.decode words[113]! = some (.logicalImm .W64 .EOR (.gpr 9) (.gpr 9) 1) := by
  rw [show words[113]! = 0xd2400129 by decide +kernel]
  rfl

def op113 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 ^^^ 1), pc := s.pc+4}

theorem op113_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .EOR (.gpr 9) (.gpr 9) 1) s = op113 s := by
  evaluateScalar op113
  all_goals try rfl

theorem dec114 : Arm64.decode words[114]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 1992)) := by
  rw [show words[114]! = 0xf903e669 by decide +kernel]
  rfl

def op114 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+1992) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op114_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+1992) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 1992)) s = op114 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op114
  all_goals try rfl

theorem dec115 : Arm64.decode words[115]! = some (.str .X64 .xzr (.Offset (.gpr 19) 2016)) := by
  rw [show words[115]! = 0xf903f27f by decide +kernel]
  rfl

def op115 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2016) (0), pc := s.pc+4}

theorem op115_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2016) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 19) 2016)) s = op115 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op115
  all_goals try rfl

theorem dec116 : Arm64.decode words[116]! = some (.moveWide .W64 .MOVN (.gpr 9) 0 0) := by
  rw [show words[116]! = 0x92800009 by decide +kernel]
  rfl

def op116 (s : State) : State :=
  {s with regs := s.regs.write 9 (-1), pc := s.pc+4}

theorem op116_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 9) 0 0) s = op116 s := by
  evaluateScalar op116
  all_goals try rfl

theorem dec117 : Arm64.decode words[117]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 19) 2000)) := by
  rw [show words[117]! = 0xf903ea69 by decide +kernel]
  rfl

def op117 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2000) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op117_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2000) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 2000)) s = op117 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op117
  all_goals try rfl

theorem dec118 : Arm64.decode words[118]! = some (.addSubImm .W64 .ADD .sp .sp 32 false) := by
  rw [show words[118]! = 0x910083ff by decide +kernel]
  rfl

def op118 (s : State) : State :=
  {s with sp := s.sp+32, pc := s.pc+4}

theorem op118_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 32 false) s = op118 s := by
  evaluateScalar op118
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

theorem dec119 : Arm64.decode words[119]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[119]! = 0xa94573fb by decide +kernel]
  rfl

def op119 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op119_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op119 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op119
  all_goals try rfl

theorem dec120 : Arm64.decode words[120]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[120]! = 0xa9446bf9 by decide +kernel]
  rfl

def op120 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op120_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op120 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op120
  all_goals try rfl

theorem dec121 : Arm64.decode words[121]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[121]! = 0xa94363f7 by decide +kernel]
  rfl

def op121 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op121_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op121 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op121
  all_goals try rfl

theorem dec122 : Arm64.decode words[122]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[122]! = 0xa9425bf5 by decide +kernel]
  rfl

def op122 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op122_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op122 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op122
  all_goals try rfl

theorem dec123 : Arm64.decode words[123]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[123]! = 0xa94153f3 by decide +kernel]
  rfl

def op123 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op123_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op123 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op123
  all_goals try rfl

theorem dec124 : Arm64.decode words[124]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show words[124]! = 0xa8c77bfd by decide +kernel]
  rfl

def op124 (s : State) : State :=
  {s with sp := s.sp+112, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op124_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) s = op124 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op124
  all_goals try rfl

theorem dec125 : Arm64.decode words[125]! = some (.ret (.gpr 30)) := by
  rw [show words[125]! = 0xd65f03c0 by decide +kernel]
  rfl

def op125 (s : State) : State :=
  {s with pc := reg s 30}

theorem op125_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op125 s := by
  evaluateScalar op125
  all_goals try rfl

end Quic.KeyUpdate.ARM64

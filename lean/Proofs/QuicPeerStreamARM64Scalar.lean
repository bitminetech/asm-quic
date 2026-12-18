import Proofs.QuicPeerStreamARM64Decode

namespace Quic.PeerStream.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def opa9b87bfd (s : State) : State :=
  {s with sp := s.sp-128, mem := (s.mem.write64 (s.sp-128) (reg s 29)).write64 (s.sp-128+8) (reg s 30), pc := s.pc+4}

theorem opa9b87bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-128) 8 = true)
    (h2 : s.mem.canWrite (s.sp-128+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))) s = opa9b87bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b87bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910003fd (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op910003fd_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op910003fd s := by
  evaluateScalar op910003fd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90153f3 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem opa90153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa90153f3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90153f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9025bf5 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem opa9025bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9025bf5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9025bf5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90363f7 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem opa90363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa90363f7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90363f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9046bf9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem opa9046bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9046bf9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9046bf9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90573fb (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem opa90573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa90573fb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90573fb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0003f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 0), pc := s.pc+4}

theorem opaa0003f8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0) s = opaa0003f8 s := by
  evaluateScalar opaa0003f8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0203f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 2), pc := s.pc+4}

theorem opaa0203f7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0) s = opaa0203f7 s := by
  evaluateScalar opaa0203f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9405029 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 1))).write 20 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem opa9405029_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 20) (.Offset (.gpr 1) 0)) s = opa9405029 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9405029
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b090313 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 24 + reg s 9), pc := s.pc+4}

theorem op8b090313_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 24) (.gpr 9) .LSL 0) s = op8b090313 s := by
  evaluateScalar op8b090313
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90033e9 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 9), pc := s.pc+4}

theorem opf90033e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 96)) s = opf90033e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd280000a (s : State) : State :=
  {s with regs := s.regs.write 10 (0), pc := s.pc+4}

theorem opd280000a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 0 0) s = opd280000a s := by
  evaluateScalar opd280000a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op37080274 (s : State) : State :=
  if ((reg s 20).setWidth 32).getLsbD 1 then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem op37080274_eq (pr : Program) (s : State) :
    pr.evalInst (.tbz .W32 true (.gpr 20) 1 76) s = op37080274 s := by
  evaluateScalar op37080274
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91002022 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 1 + 8), pc := s.pc+4}

theorem op91002022_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 1) 8 false) s = op91002022 s := by
  evaluateScalar op91002022
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91222261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + 2184), pc := s.pc+4}

theorem op91222261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 2184 false) s = op91222261 s := by
  evaluateScalar op91222261
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e3_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 104 false) s = op9101a3e3 s := by
  evaluateScalar op9101a3e3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffd9b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2452)}

theorem op97fffd9b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2452)) s = op97fffd9b s := by
  evaluateScalar op97fffd9b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94037ea (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037ea_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 104)) s = opf94037ea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037ea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100055f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) 1 false).2,pc := s.pc+4}

theorem opb100055f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 10) 1 false) s = opb100055f s := by
  evaluateScalar opb100055f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540004c1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+152} else {s with pc := s.pc+4}

theorem op540004c1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 152) s = op540004c1 s := by
  evaluateScalar op540004c1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92400289 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 20 &&& 1#64), pc := s.pc+4}

theorem op92400289_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 20) 1) s = op92400289 s := by
  evaluateScalar op92400289
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400a6b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 19+16)), pc := s.pc+4}

theorem opf9400a6b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 16)) s = opf9400a6b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400a6b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd342fe95 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 20 >>> 2), pc := s.pc+4}

theorem opd342fe95_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 21) (.gpr 20) 2 63) s = opd342fe95 s := by
  evaluateScalar opd342fe95
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0b013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 11)) true).2, pc := s.pc+4}

theorem opeb0b013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 11) .LSL 0) s = opeb0b013f s := by
  evaluateScalar opeb0b013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000101 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem op54000101_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 32) s = op54000101 s := by
  evaluateScalar op54000101
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9443669 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2152)), pc := s.pc+4}

theorem opf9443669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2152) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2152)) s = opf9443669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9443669
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0902bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb0902bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) s = opeb0902bf s := by
  evaluateScalar opeb0902bf
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540003a3 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+116} else {s with pc := s.pc+4}

theorem op540003a3_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 116) s = op540003a3 s := by
  evaluateScalar op540003a3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd28000a0 (s : State) : State :=
  {s with regs := s.regs.write 0 (5), pc := s.pc+4}

theorem opd28000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 5 0) s = opd28000a0 s := by
  evaluateScalar opd28000a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op1400001b (s : State) : State :=
  {s with pc := s.pc+108}

theorem op1400001b_eq (pr : Program) (s : State) :
    pr.evalInst (.b 108) s = op1400001b s := by
  evaluateScalar op1400001b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800080 (s : State) : State :=
  {s with regs := s.regs.write 0 (4), pc := s.pc+4}

theorem opd2800080_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 4 0) s = opd2800080 s := by
  evaluateScalar opd2800080
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000019 (s : State) : State :=
  {s with pc := s.pc+100}

theorem op14000019_eq (pr : Program) (s : State) :
    pr.evalInst (.b 100) s = op14000019 s := by
  evaluateScalar op14000019
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9443e6b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 19+2168)), pc := s.pc+4}

theorem opf9443e6b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2168) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 2168)) s = opf9443e6b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9443e6b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0b02bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 11)) true).2, pc := s.pc+4}

theorem opeb0b02bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 11) .LSL 0) s = opeb0b02bf s := by
  evaluateScalar opeb0b02bf
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54ffff82 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem op54ffff82_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS (-16)) s = op54ffff82 s := by
  evaluateScalar op54ffff82
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9443a76 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.mem.read64 (reg s 19+2160)), pc := s.pc+4}

theorem opf9443a76_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2160) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 2160)) s = opf9443a76 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9443a76
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb1602bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 22)) true).2, pc := s.pc+4}

theorem opeb1602bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0) s = opeb1602bf s := by
  evaluateScalar opeb1602bf
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000263 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem op54000263_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 76) s = op54000263 s := by
  evaluateScalar op54000263
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92400294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 &&& 1#64), pc := s.pc+4}

theorem op92400294_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 20) (.gpr 20) 1) s = op92400294 s := by
  evaluateScalar op92400294
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa160a89 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 20 ||| (reg s 22 <<< 2)), pc := s.pc+4}

theorem opaa160a89_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 9) (.gpr 20) (.gpr 22) .LSL 2) s = opaa160a89 s := by
  evaluateScalar opaa160a89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa906ffe9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+104) (reg s 9)).write64 (s.sp+104+8) 0,pc := s.pc+4}

theorem opa906ffe9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 8 = true)
    (h2 : s.mem.canWrite (s.sp+104+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) .xzr (.Offset .sp 104)) s = opa906ffe9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa906ffe9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1803e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24), pc := s.pc+4}

theorem opaa1803e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) s = opaa1803e0 s := by
  evaluateScalar opaa1803e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffcef (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3140)}

theorem op97fffcef_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3140)) s = op97fffcef s := by
  evaluateScalar op97fffcef
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb5000140 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem opb5000140_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 40) s = opb5000140 s := by
  evaluateScalar opb5000140
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910006d6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 22 + 1), pc := s.pc+4}

theorem op910006d6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) s = op910006d6 s := by
  evaluateScalar op910006d6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9043a76 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2160) (reg s 22), pc := s.pc+4}

theorem opf9043a76_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2160) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 22) (.Offset (.gpr 19) 2160)) s = opf9043a76 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9043a76
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb1502df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(reg s 21)) true).2, pc := s.pc+4}

theorem opeb1502df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) s = opeb1502df s := by
  evaluateScalar opeb1502df
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54fffee9 (s : State) : State :=
  if ConditionHolds .LS s.pstate then {s with pc := s.pc+(-36)} else {s with pc := s.pc+4}

theorem op54fffee9_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .LS (-36)) s = op54fffee9 s := by
  evaluateScalar op54fffee9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9444669 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2184)), pc := s.pc+4}

theorem opf9444669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2184) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2184)) s = opf9444669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444669
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2802c0a (s : State) : State :=
  {s with regs := s.regs.write 10 (352), pc := s.pc+4}

theorem opd2802c0a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 352 0) s = opd2802c0a s := by
  evaluateScalar opd2802c0a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf941d30b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 24+928)), pc := s.pc+4}

theorem opf941d30b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 24+928) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 24) 928)) s = opf941d30b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf941d30b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0a2d2a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 11 + reg s 9 * reg s 10), pc := s.pc+4}

theorem op9b0a2d2a_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 10) (.gpr 11)) s = op9b0a2d2a s := by
  evaluateScalar op9b0a2d2a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000003 (s : State) : State :=
  {s with pc := s.pc+12}

theorem op14000003_eq (pr : Program) (s : State) :
    pr.evalInst (.b 12) s = op14000003 s := by
  evaluateScalar op14000003
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800020 (s : State) : State :=
  {s with regs := s.regs.write 0 (1), pc := s.pc+4}

theorem opd2800020_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) s = opd2800020 s := by
  evaluateScalar opd2800020
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9002ae0 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 23) (reg s 0)).write64 (reg s 23+8) (reg s 10),pc := s.pc+4}

theorem opa9002ae0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23) 8 = true)
    (h1 : s.mem.canWrite (reg s 23+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 0) (.gpr 10) (.Offset (.gpr 23) 0)) s = opa9002ae0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9002ae0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94573fb (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem opa94573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa94573fb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94573fb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9446bf9 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem opa9446bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9446bf9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9446bf9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94363f7 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem opa94363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa94363f7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94363f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9425bf5 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem opa9425bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9425bf5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9425bf5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94153f3 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem opa94153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa94153f3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94153f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa8c87bfd (s : State) : State :=
  {s with sp := s.sp+128, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c87bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)) s = opa8c87bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8c87bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.PeerStream.ARM64

import Expected.QuicShellBindARM64Engine

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def opd61f0200 (s : State) : State :=
  {s with pc := reg s 16}

theorem opd61f0200_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = opd61f0200 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd61f0200]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+152)), pc := s.pc+4}

theorem opf9404e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+152) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 152)) s = opf9404e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9404e10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404a10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+144)), pc := s.pc+4}

theorem opf9404a10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+144) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 144)) s = opf9404a10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9404a10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404610 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+136)), pc := s.pc+4}

theorem opf9404610_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 136)) s = opf9404610 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9404610,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+88)), pc := s.pc+4}

theorem opf9402e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) s = opf9402e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9402e10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000c82 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+400} else {s with pc := s.pc+4}

theorem op54000c82_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 400) s = op54000c82 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000c82]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff64 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-624)}

theorem op97ffff64_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-624)) s = op97ffff64 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff64]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op35000b60 (s : State) : State :=
  if ((((reg s 0).setWidth 32).setWidth 64 == 0#64) != true) then {s with pc := s.pc+364} else {s with pc := s.pc+4}

theorem op35000b60_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W32 true (.gpr 0) 364) s = op35000b60 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op35000b60]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90012a9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+32) (reg s 9), pc := s.pc+4}

theorem opf90012a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+32) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 32)) s = opf90012a9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf90012a9,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op528002ea (s : State) : State :=
  {s with regs := s.regs.write 10 (23), pc := s.pc+4}

theorem op528002ea_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 10) 23 0) s = op528002ea s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op528002ea]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op52800222 (s : State) : State :=
  {s with regs := s.regs.write 2 (17), pc := s.pc+4}

theorem op52800222_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 2) 17 0) s = op52800222 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800222]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op940003a1 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3716}

theorem op940003a1_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3716) s = op940003a1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op940003a1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100041f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 0) 1 false).2,pc := s.pc+4}

theorem opb100041f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 0) 1 false) s = opb100041f s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb100041f]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540009a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+308} else {s with pc := s.pc+4}

theorem op540009a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 308) s = op540009a0 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op540009a0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op528ccfc1 (s : State) : State :=
  {s with regs := s.regs.write 1 (26238), pc := s.pc+4}

theorem op528ccfc1_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 1) 26238 0) s = op528ccfc1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op528ccfc1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op72b00081 (s : State) : State :=
  {s with regs := s.regs.write 1 (((((reg s 1).setWidth 32 &&& ~~~(65535#32 <<< 16)) ||| (32772#32 <<< 16))).setWidth 64), pc := s.pc+4}

theorem op72b00081_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVK (.gpr 1) 32772 16) s = op72b00081 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op72b00081]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910223e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 136), pc := s.pc+4}

theorem op910223e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 136 false) s = op910223e2 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910223e2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9400039b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3692}

theorem op9400039b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3692) s = op9400039b s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9400039b]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op35000820 (s : State) : State :=
  if ((((reg s 0).setWidth 32).setWidth 64 == 0#64) != true) then {s with pc := s.pc+260} else {s with pc := s.pc+4}

theorem op35000820_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W32 true (.gpr 0) 260) s = op35000820 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op35000820]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91002001 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 0 + 8), pc := s.pc+4}

theorem op91002001_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) s = op91002001 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91002001]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff57 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-676)}

theorem op97ffff57_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-676)) s = op97ffff57 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff57]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9400038e (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3640}

theorem op9400038e_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3640) s = op9400038e s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9400038e]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000384 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3600}

theorem op94000384_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3600) s = op94000384 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000384]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9400037e (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3576}

theorem op9400037e_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3576) s = op9400037e s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9400037e]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff50 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-704)}

theorem op97ffff50_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-704)) s = op97ffff50 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff50]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000379 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3556}

theorem op94000379_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3556) s = op94000379 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000379]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op35000320 (s : State) : State :=
  if ((((reg s 0).setWidth 32).setWidth 64 == 0#64) != true) then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem op35000320_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W32 true (.gpr 0) 100) s = op35000320 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op35000320]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000375 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3540}

theorem op94000375_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3540) s = op94000375 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000375]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op35000240 (s : State) : State :=
  if ((((reg s 0).setWidth 32).setWidth 64 == 0#64) != true) then {s with pc := s.pc+72} else {s with pc := s.pc+4}

theorem op35000240_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W32 true (.gpr 0) 72) s = op35000240 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op35000240]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff58 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-672)}

theorem op97ffff58_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-672)) s = op97ffff58 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff58]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff51 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-700)}

theorem op97ffff51_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-700)) s = op97ffff51 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff51]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000008 (s : State) : State :=
  {s with pc := s.pc+32}

theorem op14000008_eq (pr : Program) (s : State) :
    pr.evalInst (.b 32) s = op14000008 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op14000008]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000363 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3468}

theorem op94000363_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3468) s = op94000363 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000363]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000364 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3472}

theorem op94000364_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3472) s = op94000364 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000364]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb9001aa0 (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 21+24) ((reg s 0).setWidth 32), pc := s.pc+4}

theorem opb9001aa0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+24) 4 = true) :
    pr.evalInst (.str .W32 (.gpr 0) (.Offset (.gpr 21) 24)) s = opb9001aa0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb9001aa0,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb0000010 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem opb0000010_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = opb0000010 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb0000010]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9462610 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3144)), pc := s.pc+4}

theorem opf9462610_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3144) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3144)) s = opf9462610 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9462610,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9462210 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3136)), pc := s.pc+4}

theorem opf9462210_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3136)) s = opf9462210 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9462210,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9460a10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3088)), pc := s.pc+4}

theorem opf9460a10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3088) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3088)) s = opf9460a10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9460a10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9461210 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3104)), pc := s.pc+4}

theorem opf9461210_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3104)) s = opf9461210 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9461210,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9460e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3096)), pc := s.pc+4}

theorem opf9460e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3096) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) s = opf9460e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9460e10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf945fa10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3056)), pc := s.pc+4}

theorem opf945fa10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3056) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) s = opf945fa10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf945fa10,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9461610 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3112)), pc := s.pc+4}

theorem opf9461610_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3112) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3112)) s = opf9461610 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9461610,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.ShellUDP.Bind.ARM64.BindProof

import Proofs.QuicOnStreamFrameARM64Decode

namespace Quic.OnStreamFrame.ARM64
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

private theorem leftComm (x y z : BitVec 64) : x + (y + z) = y + (x + z) := by ac_rfl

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

def op910003fd (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op910003fd_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op910003fd s := by
  evaluateScalar op910003fd
  all_goals try rfl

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

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  evaluateScalar opaa0003f3
  all_goals try rfl

def opaa0103f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem opaa0103f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = opaa0103f4 s := by
  evaluateScalar opaa0103f4
  all_goals try rfl

def opaa0203f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 2), pc := s.pc+4}

theorem opaa0203f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) s = opaa0203f5 s := by
  evaluateScalar opaa0203f5
  all_goals try rfl

def opaa0303f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 3), pc := s.pc+4}

theorem opaa0303f6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) s = opaa0303f6 s := by
  evaluateScalar opaa0303f6
  all_goals try rfl

def opa9412697 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (reg s 20+16))).write 9 (s.mem.read64 (reg s 20+16+8)), pc := s.pc+4}

theorem opa9412697_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+16) 8 = true)
    (h1 : s.mem.canRead (reg s 20+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 9) (.Offset (.gpr 20) 16)) s = opa9412697 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9412697
  all_goals try rfl

def opab0902f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (AddWithCarry64 (reg s 23) (reg s 9) false).1, pstate := (AddWithCarry64 (reg s 23) (reg s 9) false).2, pc := s.pc+4}

theorem opab0902f8_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADDS (.gpr 24) (.gpr 23) (.gpr 9) .LSL 0) s = opab0902f8 s := by
  evaluateScalar opab0902f8
  all_goals try rfl

def op540004a2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+148} else {s with pc := s.pc+4}

theorem op540004a2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 148) s = op540004a2 s := by
  evaluateScalar op540004a2
  all_goals try rfl

def opd37eff09 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 24 >>> 62), pc := s.pc+4}

theorem opd37eff09_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 24) 62 63) s = opd37eff09 s := by
  evaluateScalar opd37eff09
  all_goals try rfl

def opb5000469 (s : State) : State :=
  if ((reg s 9 == 0#64) != true) then {s with pc := s.pc+140} else {s with pc := s.pc+4}

theorem opb5000469_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 9) 140) s = opb5000469 s := by
  evaluateScalar opb5000469
  all_goals try rfl

def opaa1603e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 22), pc := s.pc+4}

theorem opaa1603e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 22) .LSL 0) s = opaa1603e2 s := by
  evaluateScalar opaa1603e2
  all_goals try rfl

def op97ffff7b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-532)}

theorem op97ffff7b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-532)) s = op97ffff7b s := by
  evaluateScalar op97ffff7b
  all_goals try rfl

def opf94006d9 (s : State) : State :=
  {s with regs := s.regs.write 25 (s.mem.read64 (reg s 22+8)), pc := s.pc+4}

theorem opf94006d9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 22) 8)) s = opf94006d9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94006d9
  all_goals try rfl

def opb4000439 (s : State) : State :=
  if (reg s 25 == 0#64) then {s with pc := s.pc+132} else {s with pc := s.pc+4}

theorem opb4000439_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 25) 132) s = opb4000439 s := by
  evaluateScalar opb4000439
  all_goals try rfl

def op8b19027a (s : State) : State :=
  {s with regs := s.regs.write 26 (reg s 19 + reg s 25), pc := s.pc+4}

theorem op8b19027a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 26) (.gpr 19) (.gpr 25) .LSL 0) s = op8b19027a s := by
  evaluateScalar op8b19027a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9401b49 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+48)), pc := s.pc+4}

theorem opf9401b49_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 26+48) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 48)) s = opf9401b49 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9401b49
  all_goals try rfl

def opf278013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 256#64).msb, z := ((reg s 9 &&& 256#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf278013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 256) s = opf278013f s := by
  evaluateScalar opf278013f
  all_goals try rfl

def op540003a1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+116} else {s with pc := s.pc+4}

theorem op540003a1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 116) s = op540003a1 s := by
  evaluateScalar op540003a1
  all_goals try rfl

def opf9401689 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+40)), pc := s.pc+4}

theorem opf9401689_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+40) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 40)) s = opf9401689 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9401689
  all_goals try rfl

def opa90627f8 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+96) (reg s 24)).write64 (s.sp+96+8) (reg s 9), pc := s.pc+4}

theorem opa90627f8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 24) (.gpr 9) (.Offset .sp 96)) s = opa90627f8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90627f8
  all_goals try rfl

def opaa1a03e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 26), pc := s.pc+4}

theorem opaa1a03e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 26) .LSL 0) s = opaa1a03e0 s := by
  evaluateScalar opaa1a03e0
  all_goals try rfl

def opf9400289 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+0)), pc := s.pc+4}

theorem opf9400289_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) s = opf9400289 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400289
  all_goals try rfl

def op8b090261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b090261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 1) (.gpr 19) (.gpr 9) .LSL 0) s = op8b090261 s := by
  evaluateScalar op8b090261
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op910183e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 96), pc := s.pc+4}

theorem op910183e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) s = op910183e2 s := by
  evaluateScalar op910183e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa1603e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (reg s 22), pc := s.pc+4}

theorem opaa1603e3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 22) .LSL 0) s = opaa1603e3 s := by
  evaluateScalar opaa1603e3
  all_goals try rfl

def op97ffffb9 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-284)}

theorem op97ffffb9_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-284)) s = op97ffffb9 s := by
  evaluateScalar op97ffffb9
  all_goals try rfl

def opf94002c9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22+0)), pc := s.pc+4}

theorem opf94002c9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) s = opf94002c9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94002c9
  all_goals try rfl

def opb5000269 (s : State) : State :=
  if ((reg s 9 == 0#64) != true) then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem opb5000269_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 9) 76) s = opb5000269 s := by
  evaluateScalar opb5000269
  all_goals try rfl

def opf9409f49 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+312)), pc := s.pc+4}

theorem opf9409f49_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 26+312) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 312)) s = opf9409f49 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9409f49
  all_goals try rfl

def opeb0902ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb0902ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 9) .LSL 0) s = opeb0902ff s := by
  evaluateScalar opeb0902ff
  all_goals try rfl

def op9a8922e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .CS s.pstate then reg s 23 else reg s 9), pc := s.pc+4}

theorem op9a8922e9_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 9) (.gpr 23) (.gpr 9) .CS) s = op9a8922e9 s := by
  evaluateScalar op9a8922e9
  all_goals try rfl

def opeb18013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 24)) true).2, pc := s.pc+4}

theorem opeb18013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 24) .LSL 0) s = opeb18013f s := by
  evaluateScalar opeb18013f
  all_goals try rfl

def op540001c2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem op540001c2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 56) s = op540001c2 s := by
  evaluateScalar op540001c2
  all_goals try rfl

def opcb17012a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 9 - reg s 23), pc := s.pc+4}

theorem opcb17012a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 10) (.gpr 9) (.gpr 23) .LSL 0) s = opcb17012a s := by
  evaluateScalar opcb17012a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf940128b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 20+32)), pc := s.pc+4}

theorem opf940128b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+32) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 32)) s = opf940128b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940128b
  all_goals try rfl

def op8b0a016a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 11 + reg s 10), pc := s.pc+4}

theorem op8b0a016a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 11) (.gpr 10) .LSL 0) s = op8b0a016a s := by
  evaluateScalar op8b0a016a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opa90627f9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+96) (reg s 25)).write64 (s.sp+96+8) (reg s 9), pc := s.pc+4}

theorem opa90627f9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 9) (.Offset .sp 96)) s = opa90627f9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90627f9
  all_goals try rfl

def opa9072bf8 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+112) (reg s 24)).write64 (s.sp+112+8) (reg s 10), pc := s.pc+4}

theorem opa9072bf8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true)
    (h2 : s.mem.canWrite (s.sp+112+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 24) (.gpr 10) (.Offset .sp 112)) s = opa9072bf8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9072bf8
  all_goals try rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa1503e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem opaa1503e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) s = opaa1503e2 s := by
  evaluateScalar opaa1503e2
  all_goals try rfl

def op9400000c (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+48}

theorem op9400000c_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 48) s = op9400000c s := by
  evaluateScalar op9400000c
  all_goals try rfl

def op14000003 (s : State) : State :=
  {s with pc := s.pc+12}

theorem op14000003_eq (pr : Program) (s : State) :
    pr.evalInst (.b 12) s = op14000003 s := by
  evaluateScalar op14000003
  all_goals try rfl

def opd2800069 (s : State) : State :=
  {s with regs := s.regs.write 9 (3), pc := s.pc+4}

theorem opd2800069_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 3 0) s = opd2800069 s := by
  evaluateScalar opd2800069
  all_goals try rfl

def opa9007ec9 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 22) (reg s 9)).write64 (reg s 22+8) (0), pc := s.pc+4}

theorem opa9007ec9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22) 8 = true)
    (h1 : s.mem.canWrite (reg s 22+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) .xzr (.Offset (.gpr 22) 0)) s = opa9007ec9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9007ec9
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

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

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl


end Quic.OnStreamFrame.ARM64

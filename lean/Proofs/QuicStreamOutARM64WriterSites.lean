import Proofs.QuicStreamOutARM64WriterReturn

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst1076 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp) (reg s 0)).write64 (s.sp+8) (reg s 1),pc := s.pc+4}

theorem at_inst1076 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1076)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp) 8 = true)
    (hi : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 269 s] s (inst1076 s) := by
  apply wrapperAt e.geometry (size os _) ⟨269,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨269,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset .sp 0) from rfl]
  try simp at hi
  evaluateScalar inst1076
  all_goals try rfl

def inst1080 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 2)).write64 (s.sp+16+8) (reg s 25),pc := s.pc+4}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1080)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+16) 8 = true)
    (hi : s.mem.canWrite (s.sp+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 270 s] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) ⟨270,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨270,by decide⟩ = .stp .W64 (.gpr 2) (.gpr 25) (.Offset .sp 16) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst1080
  all_goals try rfl

def inst1084 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19-reg s 27),pc := s.pc+4}

theorem at_inst1084 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1084) :
    Path engine os.profile a.b [observe a.b.entry 271 s] s (inst1084 s) := by
  apply wrapperAt e.geometry (size os _) ⟨271,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨271,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst1084
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst1088 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst1088 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1088)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 272 s] s (inst1088 s) := by
  apply wrapperAt e.geometry (size os _) ⟨272,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨272,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26) 8 = true at access
  simp at access
  evaluateScalar inst1088
  all_goals try rfl

def inst1092 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) (reg s 10),pc := s.pc+4}

theorem at_inst1092 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1092)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 273 s] s (inst1092 s) := by
  apply wrapperAt e.geometry (size os _) ⟨273,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨273,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst1092
  all_goals try rfl

def inst1096 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst1096 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1096) :
    Path engine os.profile a.b [observe a.b.entry 274 s] s (inst1096 s) := by
  apply wrapperAt e.geometry (size os _) ⟨274,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨274,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst1096
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst1100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 21 &&& 7),pc := s.pc+4}

theorem at_inst1100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1100) :
    Path engine os.profile a.b [observe a.b.entry 275 s] s (inst1100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨275,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨275,by decide⟩ = .logicalImm .W64 .AND (.gpr 10) (.gpr 21) 7 from rfl]
  evaluateScalar inst1100
  all_goals try rfl

def inst1104 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 9)).write64 (s.sp+48+8) (reg s 10),pc := s.pc+4}

theorem at_inst1104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1104)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+48) 8 = true)
    (hi : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 276 s] s (inst1104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨276,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨276,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 48) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst1104
  all_goals try rfl

def inst1108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst1108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1108) :
    Path engine os.profile a.b [observe a.b.entry 277 s] s (inst1108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨277,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨277,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst1108
  all_goals try rfl

def inst1112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst1112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1112) :
    Path engine os.profile a.b [observe a.b.entry 278 s] s (inst1112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨278,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨278,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst1112
  all_goals try rfl

def inst1116 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp),pc := s.pc+4}

theorem at_inst1116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1116) :
    Path engine os.profile a.b [observe a.b.entry 279 s] s (inst1116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨279,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨279,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 0 false from rfl]
  evaluateScalar inst1116
  all_goals try rfl

def inst1120 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 23),pc := s.pc+4}

theorem at_inst1120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1120) :
    Path engine os.profile a.b [observe a.b.entry 280 s] s (inst1120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨280,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨280,by decide⟩ = .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst1120
  all_goals try rfl

def inst1124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (reg s 21 &&& (-8)),pc := s.pc+4}

theorem at_inst1124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1124) :
    Path engine os.profile a.b [observe a.b.entry 281 s] s (inst1124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨281,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨281,by decide⟩ = .logicalImm .W64 .AND (.gpr 4) (.gpr 21) 18446744073709551608 from rfl]
  evaluateScalar inst1124
  all_goals try rfl

def inst1128 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 (s.sp+64),pc := s.pc+4}

theorem at_inst1128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1128) :
    Path engine os.profile a.b [observe a.b.entry 282 s] s (inst1128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨282,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨282,by decide⟩ = .addSubImm .W64 .ADD (.gpr 5) .sp 64 false from rfl]
  evaluateScalar inst1128
  rw [BitVec.add_comm _ s.sp]
  all_goals try rfl

end Quic.StreamOut.ARM64

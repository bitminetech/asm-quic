import Proofs.QuicFramesOutARM64GateLaunch

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst580
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst584 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+80) (reg s 9),pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 80) from rfl]
  change s.mem.canWrite (s.sp + 80#64) 8 = true at access
  evaluateScalar inst584
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst588
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst592 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst592
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst596 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (inst596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst596
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst600 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+80),pc := s.pc+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 80 false from rfl]
  evaluateScalar inst600
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst604 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+88),pc := s.pc+4}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 88 false from rfl]
  evaluateScalar inst604
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1080 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 0,pc := s.pc+4}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1080) :
    Path engine os.profile a.b [observe a.b.entry 270 s] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) ⟨270,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨270,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 0 0 from rfl]
  evaluateScalar inst1080
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1084 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+80) (reg s 9),pc := s.pc+4}

theorem at_inst1084 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1084)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 271 s] s (inst1084 s) := by
  apply wrapperAt e.geometry (size os _) ⟨271,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨271,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 80) from rfl]
  change s.mem.canWrite (s.sp + 80#64) 8 = true at access
  evaluateScalar inst1084
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1088 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst1088 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1088) :
    Path engine os.profile a.b [observe a.b.entry 272 s] s (inst1088 s) := by
  apply wrapperAt e.geometry (size os _) ⟨272,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨272,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst1088
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1092 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst1092 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1092) :
    Path engine os.profile a.b [observe a.b.entry 273 s] s (inst1092 s) := by
  apply wrapperAt e.geometry (size os _) ⟨273,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨273,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst1092
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1096 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst1096 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1096) :
    Path engine os.profile a.b [observe a.b.entry 274 s] s (inst1096 s) := by
  apply wrapperAt e.geometry (size os _) ⟨274,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨274,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst1096
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+80),pc := s.pc+4}

theorem at_inst1100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1100) :
    Path engine os.profile a.b [observe a.b.entry 275 s] s (inst1100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨275,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨275,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 80 false from rfl]
  evaluateScalar inst1100
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst1104 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+88),pc := s.pc+4}

theorem at_inst1104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1104) :
    Path engine os.profile a.b [observe a.b.entry 276 s] s (inst1104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨276,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨276,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 88 false from rfl]
  evaluateScalar inst1104
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.FramesOut.ARM64

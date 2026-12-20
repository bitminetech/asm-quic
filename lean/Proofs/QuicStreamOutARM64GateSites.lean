import Proofs.QuicStreamOutARM64GateLaunch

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

def inst136 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst136
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst140
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst144
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst148
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst152
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst156
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst160
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst400
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst404
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst408 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst408
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst412
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst416 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst416
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst420
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst424
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst624 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (inst624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst624
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst628
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst632
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst636
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst640
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst644 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst644
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst648 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst648
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.ARM64

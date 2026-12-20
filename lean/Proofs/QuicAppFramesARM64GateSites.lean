import Proofs.QuicAppFramesARM64GateLaunch

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst100
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst104 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst104
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst108
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst112
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst116 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst116
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst120 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst120
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst124
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 0,pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 0 0 from rfl]
  evaluateScalar inst212
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst216 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst216
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst220
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst224
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst228
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst232
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst236
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst312
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst316
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst320
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst324
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst328
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst332
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst336 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst336
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst468
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst472
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst476
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst480
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst484
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst488
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst492 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst492
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst628
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 9),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canWrite (s.sp + 48#64) 8 = true at access
  evaluateScalar inst632
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst636
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst640
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst644 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst644
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst648 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+48),pc := s.pc+4}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 48 false from rfl]
  evaluateScalar inst648
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst652 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+56),pc := s.pc+4}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 56 false from rfl]
  evaluateScalar inst652
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64

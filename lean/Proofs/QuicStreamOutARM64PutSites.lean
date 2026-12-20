import Proofs.QuicStreamOutARM64PutReturn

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

def inst184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+32)),pc := s.pc+4}

theorem at_inst184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184)
    (access : s.mem.canRead (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (inst184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  change s.mem.canRead (s.regs.read 20+32) 8 = true at access
  simp at access
  evaluateScalar inst184
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst188 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 188)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 47 s] s (inst188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨47,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨47,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst188
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 192) :
    Path engine os.profile a.b [observe a.b.entry 48 s] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨48,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨48,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst192
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst196 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst196
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst200
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+64)),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232)
    (access : s.mem.canRead (reg s 20+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 64) from rfl]
  change s.mem.canRead (s.regs.read 20+64) 8 = true at access
  simp at access
  evaluateScalar inst232
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst236
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst240
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst244
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst248 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst248
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst280 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+104)),pc := s.pc+4}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 280)
    (access : s.mem.canRead (reg s 20+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 70 s] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨70,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨70,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 104) from rfl]
  change s.mem.canRead (s.regs.read 20+104) 8 = true at access
  simp at access
  evaluateScalar inst280
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst284 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 284)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 71 s] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) ⟨71,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨71,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst284
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst288 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 288) :
    Path engine os.profile a.b [observe a.b.entry 72 s] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) ⟨72,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨72,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst288
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst292 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 292) :
    Path engine os.profile a.b [observe a.b.entry 73 s] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨73,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨73,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst292
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst296 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 296) :
    Path engine os.profile a.b [observe a.b.entry 74 s] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) ⟨74,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨74,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst296
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst448 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+32)),pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448)
    (access : s.mem.canRead (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  change s.mem.canRead (s.regs.read 20+32) 8 = true at access
  simp at access
  evaluateScalar inst448
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst452
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst456
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst460
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst464
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+64)),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496)
    (access : s.mem.canRead (reg s 20+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 64) from rfl]
  change s.mem.canRead (s.regs.read 20+64) 8 = true at access
  simp at access
  evaluateScalar inst496
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst500
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst504 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst504
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst508 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst508
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst512 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst512
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst672 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+32)),pc := s.pc+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672)
    (access : s.mem.canRead (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  change s.mem.canRead (s.regs.read 20+32) 8 = true at access
  simp at access
  evaluateScalar inst672
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst676 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst676
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst680 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst680
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst684 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst684
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst688
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst720 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+336)),pc := s.pc+4}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720)
    (access : s.mem.canRead (reg s 20+336) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 336) from rfl]
  change s.mem.canRead (s.regs.read 20+336) 8 = true at access
  simp at access
  evaluateScalar inst720
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst724 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (inst724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst724
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst728 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst728 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (inst728 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst728
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst732 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst732 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (inst732 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst732
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst736 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst736
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.ARM64

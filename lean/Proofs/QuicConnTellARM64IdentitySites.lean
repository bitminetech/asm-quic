import Proofs.QuicConnTellARM64Epilogue

namespace Quic.ConnTell.ARM64

open Arm64
open Quic.Baseline Quic.ConnTell.Registered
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

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+24)),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172)
    (access : s.mem.canRead (reg s 19+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst172
  all_goals try rfl

def inst176 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+24) (reg s 9),pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176)
    (access : s.mem.canWrite (reg s 20+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst176
  all_goals try rfl

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180)
    (access : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst180
  all_goals try rfl

def inst184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ^^^ 0x1),pc := s.pc+4}

theorem at_inst184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (inst184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .logicalImm .W64 .EOR (.gpr 9) (.gpr 9) 0x1 from rfl]
  evaluateScalar inst184
  all_goals try rfl

def inst188 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+32) (reg s 9),pc := s.pc+4}

theorem at_inst188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 188)
    (access : s.mem.canWrite (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 47 s] s (inst188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨47,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨47,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst188
  all_goals try rfl

def inst192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+32)),pc := s.pc+4}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 192)
    (access : s.mem.canRead (reg s 19+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 48 s] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨48,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨48,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 32) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst192
  all_goals try rfl

def inst196 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+40) (reg s 9),pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196)
    (access : s.mem.canWrite (reg s 20+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 40) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst196
  all_goals try rfl

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20+48),pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 48 false from rfl]
  evaluateScalar inst200
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19+40),pc := s.pc+4}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 40 false from rfl]
  evaluateScalar inst204
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 32,pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 2) 32 0 from rfl]
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 2),pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst212
  all_goals try rfl

def inst216 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst216
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 19+2384)),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224)
    (access : s.mem.canRead (reg s 19+2384) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 2384) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+80) (reg s 2),pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228)
    (access : s.mem.canWrite (reg s 20+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .str .X64 (.gpr 2) (.Offset (.gpr 20) 80) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst228
  all_goals try rfl

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20+88),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 88 false from rfl]
  evaluateScalar inst232
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19+2392),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 2392 false from rfl]
  evaluateScalar inst236
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 2),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst240
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst244
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst252
  all_goals try rfl

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 0x1),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 0x1 from rfl]
  evaluateScalar inst256
  all_goals try rfl

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 0xfffffffffffffffd),pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 0xfffffffffffffffd from rfl]
  evaluateScalar inst260
  all_goals try rfl

def inst264 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst264
  all_goals try rfl

end Quic.ConnTell.ARM64

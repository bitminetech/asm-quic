import Proofs.QuicOnAckARM64SaveFrame

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst168 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+152} else {s with pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .cbz .W64 false (.gpr 9) 152 from rfl]
  evaluateScalar inst168
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+2200)),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172)
    (access : s.mem.canRead (reg s 19+2200) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2200) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst172
  all_goals try rfl

def inst176 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+(reg s 10 <<< 7)),pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 7 from rfl]
  evaluateScalar inst176
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 27+reg s 9),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst180
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 9+16)),pc := s.pc+4}

theorem at_inst184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184)
    (access : s.mem.canRead (reg s 9+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (inst184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst184
  all_goals try rfl

def inst188 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 9)),pc := s.pc+4}

theorem at_inst188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 188)
    (access : s.mem.canRead (reg s 9) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 47 s] s (inst188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨47,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨47,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst188
  all_goals try rfl

def inst192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 27+reg s 9),pc := s.pc+4}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 192) :
    Path engine os.profile a.b [observe a.b.entry 48 s] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨48,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨48,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst192
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst196 (s : Arm64.State) : Arm64.State :=
  if reg s 10 = 0 then {s with pc := s.pc+124} else {s with pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .cbz .W64 false (.gpr 10) 124 from rfl]
  evaluateScalar inst196
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 9+16)),pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200)
    (access : s.mem.canRead (reg s 9+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst200
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 11 &&& 0x3),pc := s.pc+4}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .logicalImm .W64 .AND (.gpr 12) (.gpr 11) 0x3 from rfl]
  evaluateScalar inst204
  all_goals try rfl

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 20)) true).2,pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+96} else {s with pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .bCond .NE 96 from rfl]
  evaluateScalar inst212
  all_goals try rfl

def inst216 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (reg s 9)),pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216)
    (access : s.mem.canRead (reg s 9) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst216
  all_goals try rfl

end Quic.OnAck.ARM64

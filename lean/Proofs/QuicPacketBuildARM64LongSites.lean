import Proofs.QuicPacketBuildARM64Short

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 195,pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 195 0 from rfl]
  evaluateScalar inst140
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (((reg s 9).setWidth 32 ||| ((reg s 20).setWidth 32 <<< 5)).setWidth 64),pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .logicalShift .W32 .ORR (.gpr 9) (.gpr 9) (.gpr 20) .LSL 5 from rfl]
  evaluateScalar inst144
  all_goals try rfl

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+4),mem := s.mem.write32 (reg s 24) ((reg s 9).setWidth 32),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148)
    (access : s.mem.canWrite (reg s 24) 4 = true) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .str .W32 (.gpr 9) (.PostIndex (.gpr 24) 4) from rfl]
  change s.mem.canWrite (s.regs.read 24#5) 4 = true at access
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst152
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+1),mem := s.mem.write8 (reg s 24) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156)
    (access : s.mem.canWrite (reg s 24) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 24) 1) from rfl]
  change s.mem.canWrite (s.regs.read 24#5) 1 = true at access
  evaluateScalar inst156
  all_goals try rfl

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 19+104)),pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160)
    (access : s.mem.canRead (reg s 19+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 104) from rfl]
  change s.mem.canRead (s.regs.read 19#5+104#64) 8 = true at access
  evaluateScalar inst160
  all_goals try rfl

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+1),mem := s.mem.write8 (reg s 24) ((reg s 2).setWidth 8),pc := s.pc+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164)
    (access : s.mem.canWrite (reg s 24) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .str .B8 (.gpr 2) (.PostIndex (.gpr 24) 1) from rfl]
  change s.mem.canWrite (s.regs.read 24#5) 1 = true at access
  evaluateScalar inst164
  all_goals try rfl

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 24),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst168
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19+112),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 112 false from rfl]
  evaluateScalar inst172
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst196 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 8,pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 8 0 from rfl]
  evaluateScalar inst196
  all_goals try rfl

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst200
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+96)),pc := s.pc+4}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204)
    (access : s.mem.canRead (reg s 19+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 96) from rfl]
  change s.mem.canRead (s.regs.read 19#5+96#64) 8 = true at access
  evaluateScalar inst204
  all_goals try rfl

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+8),mem := s.mem.write64 (reg s 0) (reg s 9),pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208)
    (access : s.mem.canWrite (reg s 0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .str .X64 (.gpr 9) (.PostIndex (.gpr 0) 8) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 8 = true at access
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 0),pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst212
  all_goals try rfl

end Quic.PacketBuild.ARM64

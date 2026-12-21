import Proofs.QuicPacketBuildARM64Long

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

def inst216 (s : Arm64.State) : Arm64.State :=
  if reg s 20 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+160}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .cbz .W64 true (.gpr 20) 160 from rfl]
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220)
    (access : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16) from rfl]
  change s.mem.canRead (s.regs.read 19#5+16#64) 8 = true at access
  evaluateScalar inst220
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 19+336)),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224)
    (access : s.mem.canRead (reg s 19+336) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 336) from rfl]
  change s.mem.canRead (s.regs.read 19#5+336#64) 8 = true at access
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(0#64)) true).2,pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false from rfl]
  evaluateScalar inst228
  all_goals try rfl

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .EQ s.pstate then reg s 1 else 0),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .condSelect .W64 .CSEL (.gpr 1) (.gpr 1) .xzr .EQ from rfl]
  evaluateScalar inst232
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 24),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst236
  all_goals try rfl

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22+1176),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .addSubImm .W64 .ADD (.gpr 10) (.gpr 22) 1176 false from rfl]
  evaluateScalar inst240
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10-reg s 24),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst244
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~(reg s 10)) true).2,pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst248
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+280} else {s with pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .bCond .HI 280 from rfl]
  evaluateScalar inst252
  all_goals try rfl

end Quic.PacketBuild.ARM64

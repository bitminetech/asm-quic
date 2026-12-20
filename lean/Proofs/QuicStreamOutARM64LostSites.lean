import Proofs.QuicStreamOutARM64ThroughFinish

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

def inst828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+128)),pc := s.pc+4}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 828)
    (access : s.mem.canRead (reg s 20+128) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 207 s] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨207,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨207,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 128) from rfl]
  change s.mem.canRead (s.regs.read 20#5+128#64) 8 = true at access
  evaluateScalar inst828
  all_goals try rfl

def inst832 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 255).msb,z := (reg s 9 &&& 255) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 832) :
    Path engine os.profile a.b [observe a.b.entry 208 s] s (inst832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨208,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨208,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 255 from rfl]
  evaluateScalar inst832
  all_goals try rfl

def inst836 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .bCond .EQ 76 from rfl]
  evaluateScalar inst836
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 10 (s.mem.read64 (reg s 20+136))).write 11 (s.mem.read64 (reg s 20+136+8)),pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840)
    (lo : s.mem.canRead (reg s 20+136) 8 = true) (hi : s.mem.canRead (reg s 20+136+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 20) 136) from rfl]
  change s.mem.canRead (s.regs.read 20#5+136#64) 8 = true at lo
  change s.mem.canRead (s.regs.read 20#5+136#64+8#64) 8 = true at hi
  evaluateScalar inst840
  all_goals try rfl

def inst844 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 11-reg s 10),pc := s.pc+4}

theorem at_inst844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (inst844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .addSubShift .W64 .SUB (.gpr 2) (.gpr 11) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst844
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst848 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 10),pc := s.pc+4}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 848) :
    Path engine os.profile a.b [observe a.b.entry 212 s] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨212,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨212,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst848
  all_goals try rfl

def inst852 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 0,pc := s.pc+4}

theorem at_inst852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 852) :
    Path engine os.profile a.b [observe a.b.entry 213 s] s (inst852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨213,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨213,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 0 0 from rfl]
  evaluateScalar inst852
  all_goals try rfl

def inst856 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 0,pc := s.pc+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 856) :
    Path engine os.profile a.b [observe a.b.entry 214 s] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨214,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨214,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 0 0 from rfl]
  evaluateScalar inst856
  all_goals try rfl

def inst860 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+216}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 860) :
    Path engine os.profile a.b [observe a.b.entry 215 s] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨215,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨215,by decide⟩ = .b 216 from rfl]
  evaluateScalar inst860
  all_goals try rfl

end Quic.StreamOut.ARM64

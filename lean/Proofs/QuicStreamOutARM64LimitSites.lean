import Proofs.QuicStreamOutFlow
import Proofs.QuicStreamOutARM64FinishPair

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

def inst968 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+104)),pc := s.pc+4}

theorem at_inst968 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 968)
    (access : s.mem.canRead (reg s 20+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 242 s] s (inst968 s) := by
  apply wrapperAt e.geometry (size os _) ⟨242,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨242,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 104) from rfl]
  change s.mem.canRead (s.regs.read 20#5+104#64) 8 = true at access
  evaluateScalar inst968
  all_goals try rfl

def inst972 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 20+96)),pc := s.pc+4}

theorem at_inst972 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 972)
    (access : s.mem.canRead (reg s 20+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 243 s] s (inst972 s) := by
  apply wrapperAt e.geometry (size os _) ⟨243,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨243,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 96) from rfl]
  change s.mem.canRead (s.regs.read 20#5+96#64) 8 = true at access
  evaluateScalar inst972
  all_goals try rfl

def inst976 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 11-reg s 10),pc := s.pc+4}

theorem at_inst976 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 976) :
    Path engine os.profile a.b [observe a.b.entry 244 s] s (inst976 s) := by
  apply wrapperAt e.geometry (size os _) ⟨244,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨244,by decide⟩ = .addSubShift .W64 .SUB (.gpr 2) (.gpr 11) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst976
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst980 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (reg s 20+120)),pc := s.pc+4}

theorem at_inst980 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 980)
    (access : s.mem.canRead (reg s 20+120) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 245 s] s (inst980 s) := by
  apply wrapperAt e.geometry (size os _) ⟨245,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨245,by decide⟩ = .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 20) 120) from rfl]
  change s.mem.canRead (s.regs.read 20#5+120#64) 8 = true at access
  evaluateScalar inst980
  all_goals try rfl

def inst984 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 12-reg s 10),pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 10)) true).2,pc := s.pc+4}

theorem at_inst984 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 984) :
    Path engine os.profile a.b [observe a.b.entry 246 s] s (inst984 s) := by
  apply wrapperAt e.geometry (size os _) ⟨246,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨246,by decide⟩ = .addSubShift .W64 .SUBS (.gpr 12) (.gpr 12) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst984
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst988 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (if ConditionHolds .CC s.pstate then 0 else reg s 12),pc := s.pc+4}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 988) :
    Path engine os.profile a.b [observe a.b.entry 247 s] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) ⟨247,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨247,by decide⟩ = .condSelect .W64 .CSEL (.gpr 12) .xzr (.gpr 12) .CC from rfl]
  evaluateScalar inst988
  all_goals try rfl

def inst992 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(reg s 12)) true).2,pc := s.pc+4}

theorem at_inst992 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 992) :
    Path engine os.profile a.b [observe a.b.entry 248 s] s (inst992 s) := by
  apply wrapperAt e.geometry (size os _) ⟨248,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨248,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst992
  all_goals try rfl

def inst996 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (if ConditionHolds .LS s.pstate then reg s 2 else reg s 12),pc := s.pc+4}

theorem at_inst996 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 996) :
    Path engine os.profile a.b [observe a.b.entry 249 s] s (inst996 s) := by
  apply wrapperAt e.geometry (size os _) ⟨249,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨249,by decide⟩ = .condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 12) .LS from rfl]
  evaluateScalar inst996
  all_goals try rfl

def inst1000 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (reg s 19+2112)),pc := s.pc+4}

theorem at_inst1000 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1000)
    (access : s.mem.canRead (reg s 19+2112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 250 s] s (inst1000 s) := by
  apply wrapperAt e.geometry (size os _) ⟨250,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨250,by decide⟩ = .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 19) 2112) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2112#64) 8 = true at access
  evaluateScalar inst1000
  all_goals try rfl

def inst1004 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 19+2120)),pc := s.pc+4}

theorem at_inst1004 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1004)
    (access : s.mem.canRead (reg s 19+2120) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 251 s] s (inst1004 s) := by
  apply wrapperAt e.geometry (size os _) ⟨251,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨251,by decide⟩ = .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 19) 2120) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2120#64) 8 = true at access
  evaluateScalar inst1004
  all_goals try rfl

def inst1008 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 12-reg s 13),pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 13)) true).2,pc := s.pc+4}

theorem at_inst1008 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1008) :
    Path engine os.profile a.b [observe a.b.entry 252 s] s (inst1008 s) := by
  apply wrapperAt e.geometry (size os _) ⟨252,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨252,by decide⟩ = .addSubShift .W64 .SUBS (.gpr 12) (.gpr 12) (.gpr 13) .LSL 0 from rfl]
  evaluateScalar inst1008
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst1012 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (if ConditionHolds .CC s.pstate then 0 else reg s 12),pc := s.pc+4}

theorem at_inst1012 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1012) :
    Path engine os.profile a.b [observe a.b.entry 253 s] s (inst1012 s) := by
  apply wrapperAt e.geometry (size os _) ⟨253,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨253,by decide⟩ = .condSelect .W64 .CSEL (.gpr 12) .xzr (.gpr 12) .CC from rfl]
  evaluateScalar inst1012
  all_goals try rfl

def inst1016 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(reg s 12)) true).2,pc := s.pc+4}

theorem at_inst1016 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1016) :
    Path engine os.profile a.b [observe a.b.entry 254 s] s (inst1016 s) := by
  apply wrapperAt e.geometry (size os _) ⟨254,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨254,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst1016
  all_goals try rfl

def inst1020 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (if ConditionHolds .LS s.pstate then reg s 2 else reg s 12),pc := s.pc+4}

theorem at_inst1020 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1020) :
    Path engine os.profile a.b [observe a.b.entry 255 s] s (inst1020 s) := by
  apply wrapperAt e.geometry (size os _) ⟨255,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨255,by decide⟩ = .condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 12) .LS from rfl]
  evaluateScalar inst1020
  all_goals try rfl

end Quic.StreamOut.ARM64

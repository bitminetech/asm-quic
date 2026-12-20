import Proofs.QuicOnClientHelloARM64ReadHeader

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst856 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+32)),pc := s.pc+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 856)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 214 s] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨214,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨214,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 32) from rfl]
  change s.mem.canRead (s.sp+32#64) 8 = true at access
  evaluateScalar inst856
  all_goals try rfl

def inst860 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~43#64) true).2,pc := s.pc+4}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 860) :
    Path engine os.profile a.b [observe a.b.entry 215 s] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨215,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨215,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 43 false from rfl]
  evaluateScalar inst860
  all_goals try rfl

def inst864 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem at_inst864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (inst864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .bCond .EQ 48 from rfl]
  evaluateScalar inst864
  all_goals try rfl

def inst868 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~10#64) true).2,pc := s.pc+4}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 10 false from rfl]
  evaluateScalar inst868
  all_goals try rfl

def inst872 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+220} else {s with pc := s.pc+4}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .bCond .EQ 220 from rfl]
  evaluateScalar inst872
  all_goals try rfl

def inst876 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~51#64) true).2,pc := s.pc+4}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 876) :
    Path engine os.profile a.b [observe a.b.entry 219 s] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) ⟨219,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨219,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 51 false from rfl]
  evaluateScalar inst876
  all_goals try rfl

def inst880 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+420} else {s with pc := s.pc+4}

theorem at_inst880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (inst880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .bCond .EQ 420 from rfl]
  evaluateScalar inst880
  all_goals try rfl

def inst884 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~13#64) true).2,pc := s.pc+4}

theorem at_inst884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (inst884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 13 false from rfl]
  evaluateScalar inst884
  all_goals try rfl

def inst888 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+772} else {s with pc := s.pc+4}

theorem at_inst888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (inst888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .bCond .EQ 772 from rfl]
  evaluateScalar inst888
  all_goals try rfl

def inst892 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~16#64) true).2,pc := s.pc+4}

theorem at_inst892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (inst892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 16 false from rfl]
  evaluateScalar inst892
  all_goals try rfl

def inst896 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+864} else {s with pc := s.pc+4}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .bCond .EQ 864 from rfl]
  evaluateScalar inst896
  all_goals try rfl

def inst900 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~57#64) true).2,pc := s.pc+4}

theorem at_inst900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (inst900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 57 false from rfl]
  evaluateScalar inst900
  all_goals try rfl

def inst904 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+948} else {s with pc := s.pc+4}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 904) :
    Path engine os.profile a.b [observe a.b.entry 226 s] s (inst904 s) := by
  apply wrapperAt e.geometry (size os _) ⟨226,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨226,by decide⟩ = .bCond .EQ 948 from rfl]
  evaluateScalar inst904
  all_goals try rfl

def inst908 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-248)}

theorem at_inst908 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 908) :
    Path engine os.profile a.b [observe a.b.entry 227 s] s (inst908 s) := by
  apply wrapperAt e.geometry (size os _) ⟨227,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨227,by decide⟩ = .b (-248) from rfl]
  evaluateScalar inst908
  all_goals try rfl

end Quic.OnClientHello.ARM64

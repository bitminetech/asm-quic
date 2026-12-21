import Proofs.QuicFramesOutARM64WritePing

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst952 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2,pc := s.pc+4}

theorem at_inst952 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 952) :
    Path engine os.profile a.b [observe a.b.entry 238 s] s (inst952 s) := by
  apply wrapperAt e.geometry (size os _) ⟨238,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨238,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false from rfl]
  evaluateScalar inst952
  all_goals try rfl

def inst956 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+72} else {s with pc := s.pc+4}

theorem at_inst956 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 956) :
    Path engine os.profile a.b [observe a.b.entry 239 s] s (inst956 s) := by
  apply wrapperAt e.geometry (size os _) ⟨239,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨239,by decide⟩ = .bCond .NE 72 from rfl]
  evaluateScalar inst956
  all_goals try rfl

def inst960 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+8)),pc := s.pc+4}

theorem at_inst960 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 960)
    (access : s.mem.canRead (reg s 19+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 240 s] s (inst960 s) := by
  apply wrapperAt e.geometry (size os _) ⟨240,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨240,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8) from rfl]
  change s.mem.canRead (s.regs.read 19#5+8#64) 8 = true at access
  evaluateScalar inst960
  all_goals try rfl

def inst964 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(2#64)) true).2,pc := s.pc+4}

theorem at_inst964 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 964) :
    Path engine os.profile a.b [observe a.b.entry 241 s] s (inst964 s) := by
  apply wrapperAt e.geometry (size os _) ⟨241,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨241,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false from rfl]
  evaluateScalar inst964
  all_goals try rfl

def inst968 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+60} else {s with pc := s.pc+4}

theorem at_inst968 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 968) :
    Path engine os.profile a.b [observe a.b.entry 242 s] s (inst968 s) := by
  apply wrapperAt e.geometry (size os _) ⟨242,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨242,by decide⟩ = .bCond .NE 60 from rfl]
  evaluateScalar inst968
  all_goals try rfl

def inst1028 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 23+40)),pc := s.pc+4}

theorem at_inst1028 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1028)
    (access : s.mem.canRead (reg s 23+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 257 s] s (inst1028 s) := by
  apply wrapperAt e.geometry (size os _) ⟨257,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨257,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 40) from rfl]
  change s.mem.canRead (s.regs.read 23#5+40#64) 8 = true at access
  evaluateScalar inst1028
  all_goals try rfl

def inst1032 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2).msb,z := (reg s 9 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst1032 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1032) :
    Path engine os.profile a.b [observe a.b.entry 258 s] s (inst1032 s) := by
  apply wrapperAt e.geometry (size os _) ⟨258,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨258,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2 from rfl]
  evaluateScalar inst1032
  all_goals try rfl

def inst1036 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+112} else {s with pc := s.pc+4}

theorem at_inst1036 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1036) :
    Path engine os.profile a.b [observe a.b.entry 259 s] s (inst1036 s) := by
  apply wrapperAt e.geometry (size os _) ⟨259,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨259,by decide⟩ = .bCond .NE 112 from rfl]
  evaluateScalar inst1036
  all_goals try rfl

def inst1040 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst1040 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1040)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 260 s] s (inst1040 s) := by
  apply wrapperAt e.geometry (size os _) ⟨260,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨260,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst1040
  all_goals try rfl

def inst1044 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 8).msb,z := (reg s 9 &&& 8) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst1044 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1044) :
    Path engine os.profile a.b [observe a.b.entry 261 s] s (inst1044 s) := by
  apply wrapperAt e.geometry (size os _) ⟨261,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨261,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 8 from rfl]
  evaluateScalar inst1044
  all_goals try rfl

def inst1048 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem at_inst1048 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1048) :
    Path engine os.profile a.b [observe a.b.entry 262 s] s (inst1048 s) := by
  apply wrapperAt e.geometry (size os _) ⟨262,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨262,by decide⟩ = .bCond .NE 24 from rfl]
  evaluateScalar inst1048
  all_goals try rfl

def inst1052 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2,pc := s.pc+4}

theorem at_inst1052 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1052) :
    Path engine os.profile a.b [observe a.b.entry 263 s] s (inst1052 s) := by
  apply wrapperAt e.geometry (size os _) ⟨263,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨263,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false from rfl]
  evaluateScalar inst1052
  all_goals try rfl

def inst1056 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+104} else {s with pc := s.pc+4}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1056) :
    Path engine os.profile a.b [observe a.b.entry 264 s] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) ⟨264,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨264,by decide⟩ = .bCond .NE 104 from rfl]
  evaluateScalar inst1056
  all_goals try rfl

def inst1060 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst1060 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1060)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 265 s] s (inst1060 s) := by
  apply wrapperAt e.geometry (size os _) ⟨265,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨265,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19#5+72#64) 8 = true at access
  evaluateScalar inst1060
  all_goals try rfl

def inst1064 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 8192).msb,z := (reg s 9 &&& 8192) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst1064 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1064) :
    Path engine os.profile a.b [observe a.b.entry 266 s] s (inst1064 s) := by
  apply wrapperAt e.geometry (size os _) ⟨266,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨266,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 8192 from rfl]
  evaluateScalar inst1064
  all_goals try rfl

def inst1068 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+92} else {s with pc := s.pc+4}

theorem at_inst1068 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1068) :
    Path engine os.profile a.b [observe a.b.entry 267 s] s (inst1068 s) := by
  apply wrapperAt e.geometry (size os _) ⟨267,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨267,by decide⟩ = .bCond .EQ 92 from rfl]
  evaluateScalar inst1068
  all_goals try rfl

def inst1072 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 22)) true).2,pc := s.pc+4}

theorem at_inst1072 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1072) :
    Path engine os.profile a.b [observe a.b.entry 268 s] s (inst1072 s) := by
  apply wrapperAt e.geometry (size os _) ⟨268,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨268,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst1072
  all_goals try rfl

def inst1076 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+84} else {s with pc := s.pc+4}

theorem at_inst1076 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1076) :
    Path engine os.profile a.b [observe a.b.entry 269 s] s (inst1076 s) := by
  apply wrapperAt e.geometry (size os _) ⟨269,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨269,by decide⟩ = .bCond .CS 84 from rfl]
  evaluateScalar inst1076
  all_goals try rfl

end Quic.FramesOut.ARM64

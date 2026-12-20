import Proofs.QuicStreamOutARM64FlowControl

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

def inst1024 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst1024 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1024)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 256 s] s (inst1024 s) := by
  apply wrapperAt e.geometry (size os _) ⟨256,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨256,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst1024
  all_goals try rfl

def inst1028 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 0,pc := s.pc+4}

theorem at_inst1028 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1028) :
    Path engine os.profile a.b [observe a.b.entry 257 s] s (inst1028 s) := by
  apply wrapperAt e.geometry (size os _) ⟨257,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨257,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 0 0 from rfl]
  evaluateScalar inst1028
  all_goals try rfl

def inst1032 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 16).msb,z := (reg s 9 &&& 16) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst1032 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1032) :
    Path engine os.profile a.b [observe a.b.entry 258 s] s (inst1032 s) := by
  apply wrapperAt e.geometry (size os _) ⟨258,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨258,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 16 from rfl]
  evaluateScalar inst1032
  all_goals try rfl

def inst1036 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem at_inst1036 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1036) :
    Path engine os.profile a.b [observe a.b.entry 259 s] s (inst1036 s) := by
  apply wrapperAt e.geometry (size os _) ⟨259,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨259,by decide⟩ = .bCond .EQ 24 from rfl]
  evaluateScalar inst1036
  all_goals try rfl

def inst1040 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 32).msb,z := (reg s 9 &&& 32) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst1040 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1040) :
    Path engine os.profile a.b [observe a.b.entry 260 s] s (inst1040 s) := by
  apply wrapperAt e.geometry (size os _) ⟨260,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨260,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 32 from rfl]
  evaluateScalar inst1040
  all_goals try rfl

def inst1044 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst1044 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1044) :
    Path engine os.profile a.b [observe a.b.entry 261 s] s (inst1044 s) := by
  apply wrapperAt e.geometry (size os _) ⟨261,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨261,by decide⟩ = .bCond .NE 16 from rfl]
  evaluateScalar inst1044
  all_goals try rfl

def inst1048 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 10+reg s 2),pc := s.pc+4}

theorem at_inst1048 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1048) :
    Path engine os.profile a.b [observe a.b.entry 262 s] s (inst1048 s) := by
  apply wrapperAt e.geometry (size os _) ⟨262,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨262,by decide⟩ = .addSubShift .W64 .ADD (.gpr 12) (.gpr 10) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst1048
  rw [BitVec.add_comm]

def inst1052 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst1052 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1052) :
    Path engine os.profile a.b [observe a.b.entry 263 s] s (inst1052 s) := by
  apply wrapperAt e.geometry (size os _) ⟨263,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨263,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst1052
  all_goals try rfl

def inst1056 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .NE s.pstate then 0 else 1),pc := s.pc+4}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1056) :
    Path engine os.profile a.b [observe a.b.entry 264 s] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) ⟨264,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨264,by decide⟩ = .condSelect .W64 .CSINC (.gpr 1) .xzr .xzr .NE from rfl]
  evaluateScalar inst1056
  all_goals try rfl

def inst1060 (s : Arm64.State) : Arm64.State :=
  if reg s 1 ≠ 0 then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst1060 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1060) :
    Path engine os.profile a.b [observe a.b.entry 265 s] s (inst1060 s) := by
  apply wrapperAt e.geometry (size os _) ⟨265,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨265,by decide⟩ = .cbz .W64 true (.gpr 1) 8 from rfl]
  evaluateScalar inst1060
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1064 (s : Arm64.State) : Arm64.State :=
  if reg s 2 = 0 then {s with pc := s.pc+152} else {s with pc := s.pc+4}

theorem at_inst1064 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1064) :
    Path engine os.profile a.b [observe a.b.entry 266 s] s (inst1064 s) := by
  apply wrapperAt e.geometry (size os _) ⟨266,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨266,by decide⟩ = .cbz .W64 false (.gpr 2) 152 from rfl]
  evaluateScalar inst1064
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1068 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 10),pc := s.pc+4}

theorem at_inst1068 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1068) :
    Path engine os.profile a.b [observe a.b.entry 267 s] s (inst1068 s) := by
  apply wrapperAt e.geometry (size os _) ⟨267,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨267,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1068
  all_goals try rfl

def inst1072 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 2,pc := s.pc+4}

theorem at_inst1072 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1072) :
    Path engine os.profile a.b [observe a.b.entry 268 s] s (inst1072 s) := by
  apply wrapperAt e.geometry (size os _) ⟨268,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨268,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 2 0 from rfl]
  evaluateScalar inst1072
  all_goals try rfl

end Quic.StreamOut.ARM64

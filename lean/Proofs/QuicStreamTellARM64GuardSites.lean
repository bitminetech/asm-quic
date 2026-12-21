import Proofs.QuicStreamTellARM64LatePair

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline Quic.StreamTell.Registered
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

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst528
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  if (reg s 9).getLsbD 8 then {s with pc := s.pc+136} else {s with pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .tbz .W32 true (.gpr 9) 8 136 from rfl]
  evaluateScalar inst532
  all_goals first | rfl | (split <;> simp_all)

def inst536 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 24576).msb,z := (reg s 9 &&& 24576) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 536) :
    Path engine os.profile a.b [observe a.b.entry 134 s] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) ⟨134,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨134,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 24576 from rfl]
  evaluateScalar inst536
  all_goals try rfl

def inst540 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+128} else {s with pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .bCond .NE 128 from rfl]
  evaluateScalar inst540
  all_goals try rfl

def inst544 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+328)),pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544)
    (access : s.mem.canRead (reg s 20+328) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 328) from rfl]
  change s.mem.canRead (s.regs.read 20+328) 8 = true at access
  simp at access
  evaluateScalar inst544
  all_goals try rfl

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 20+312)),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548)
    (access : s.mem.canRead (reg s 20+312) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 312) from rfl]
  change s.mem.canRead (s.regs.read 20+312) 8 = true at access
  simp at access
  evaluateScalar inst548
  all_goals try rfl

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst552
  all_goals try rfl

def inst556 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+112} else {s with pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .bCond .NE 112 from rfl]
  evaluateScalar inst556
  all_goals try rfl

def inst668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst668
  all_goals try rfl

def inst672 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 8).msb,z := (reg s 9 &&& 8) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 8 from rfl]
  evaluateScalar inst672
  all_goals try rfl

def inst676 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+120} else {s with pc := s.pc+4}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .bCond .EQ 120 from rfl]
  evaluateScalar inst676
  all_goals try rfl

def inst796 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+112)),pc := s.pc+4}

theorem at_inst796 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 796)
    (access : s.mem.canRead (reg s 20+112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 199 s] s (inst796 s) := by
  apply wrapperAt e.geometry (size os _) ⟨199,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨199,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 112) from rfl]
  change s.mem.canRead (s.regs.read 20+112) 8 = true at access
  simp at access
  evaluateScalar inst796
  all_goals try rfl

def inst800 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+344)),pc := s.pc+4}

theorem at_inst800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 800)
    (access : s.mem.canRead (reg s 20+344) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 200 s] s (inst800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨200,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨200,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 344) from rfl]
  change s.mem.canRead (s.regs.read 20+344) 8 = true at access
  simp at access
  evaluateScalar inst800
  all_goals try rfl

def inst804 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2,pc := s.pc+4}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 804) :
    Path engine os.profile a.b [observe a.b.entry 201 s] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨201,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨201,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst804
  all_goals try rfl

def inst808 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+116} else {s with pc := s.pc+4}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 808) :
    Path engine os.profile a.b [observe a.b.entry 202 s] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨202,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨202,by decide⟩ = .bCond .EQ 116 from rfl]
  evaluateScalar inst808
  all_goals try rfl

def inst940 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst940 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 940)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 235 s] s (inst940 s) := by
  apply wrapperAt e.geometry (size os _) ⟨235,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨235,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst940
  all_goals try rfl

def inst944 (s : Arm64.State) : Arm64.State :=
  if (reg s 9).getLsbD 6 then {s with pc := s.pc+4} else {s with pc := s.pc+120}

theorem at_inst944 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 944) :
    Path engine os.profile a.b [observe a.b.entry 236 s] s (inst944 s) := by
  apply wrapperAt e.geometry (size os _) ⟨236,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨236,by decide⟩ = .tbz .W32 false (.gpr 9) 6 120 from rfl]
  evaluateScalar inst944
  all_goals first | rfl | (split <;> simp_all)

def inst948 (s : Arm64.State) : Arm64.State :=
  if (reg s 9).getLsbD 8 then {s with pc := s.pc+4} else {s with pc := s.pc+116}

theorem at_inst948 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 948) :
    Path engine os.profile a.b [observe a.b.entry 237 s] s (inst948 s) := by
  apply wrapperAt e.geometry (size os _) ⟨237,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨237,by decide⟩ = .tbz .W32 false (.gpr 9) 8 116 from rfl]
  evaluateScalar inst948
  all_goals first | rfl | (split <;> simp_all)

def inst952 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 24576).msb,z := (reg s 9 &&& 24576) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst952 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 952) :
    Path engine os.profile a.b [observe a.b.entry 238 s] s (inst952 s) := by
  apply wrapperAt e.geometry (size os _) ⟨238,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨238,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 24576 from rfl]
  evaluateScalar inst952
  all_goals try rfl

def inst956 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+108} else {s with pc := s.pc+4}

theorem at_inst956 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 956) :
    Path engine os.profile a.b [observe a.b.entry 239 s] s (inst956 s) := by
  apply wrapperAt e.geometry (size os _) ⟨239,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨239,by decide⟩ = .bCond .EQ 108 from rfl]
  evaluateScalar inst956
  all_goals try rfl

def inst960 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 1544,pc := s.pc+4}

theorem at_inst960 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 960) :
    Path engine os.profile a.b [observe a.b.entry 240 s] s (inst960 s) := by
  apply wrapperAt e.geometry (size os _) ⟨240,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨240,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 10) 1544 0 from rfl]
  evaluateScalar inst960
  all_goals try rfl

def inst964 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& reg s 10).msb,z := (reg s 9 &&& reg s 10) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst964 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 964) :
    Path engine os.profile a.b [observe a.b.entry 241 s] s (inst964 s) := by
  apply wrapperAt e.geometry (size os _) ⟨241,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨241,by decide⟩ = .logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst964
  all_goals try rfl

def inst968 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+96} else {s with pc := s.pc+4}

theorem at_inst968 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 968) :
    Path engine os.profile a.b [observe a.b.entry 242 s] s (inst968 s) := by
  apply wrapperAt e.geometry (size os _) ⟨242,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨242,by decide⟩ = .bCond .NE 96 from rfl]
  evaluateScalar inst968
  all_goals try rfl

def inst972 (s : Arm64.State) : Arm64.State :=
  if (reg s 9).getLsbD 0 then {s with pc := s.pc+64} else {s with pc := s.pc+4}

theorem at_inst972 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 972) :
    Path engine os.profile a.b [observe a.b.entry 243 s] s (inst972 s) := by
  apply wrapperAt e.geometry (size os _) ⟨243,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨243,by decide⟩ = .tbz .W32 true (.gpr 9) 0 64 from rfl]
  evaluateScalar inst972
  all_goals first | rfl | (split <;> simp_all)

end Quic.StreamTell.ARM64

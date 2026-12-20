import Proofs.QuicStreamOutARM64Reset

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

def inst924 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 11 (s.mem.read64 (reg s 20+96))).write 10 (s.mem.read64 (reg s 20+96+8)),pc := s.pc+4}

theorem at_inst924 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 924)
    (lo : s.mem.canRead (reg s 20+96) 8 = true) (hi : s.mem.canRead (reg s 20+96+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 231 s] s (inst924 s) := by
  apply wrapperAt e.geometry (size os _) ⟨231,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨231,by decide⟩ = .ldp .W64 false (.gpr 11) (.gpr 10) (.Offset (.gpr 20) 96) from rfl]
  change s.mem.canRead (s.regs.read 20#5+96#64) 8 = true at lo
  change s.mem.canRead (s.regs.read 20#5+96#64+8#64) 8 = true at hi
  evaluateScalar inst924
  all_goals try rfl

def inst928 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst928 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 928) :
    Path engine os.profile a.b [observe a.b.entry 232 s] s (inst928 s) := by
  apply wrapperAt e.geometry (size os _) ⟨232,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨232,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst928
  all_goals try rfl

def inst932 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem at_inst932 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 932) :
    Path engine os.profile a.b [observe a.b.entry 233 s] s (inst932 s) := by
  apply wrapperAt e.geometry (size os _) ⟨233,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨233,by decide⟩ = .bCond .CC 36 from rfl]
  evaluateScalar inst932
  all_goals try rfl

def inst936 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 11),pc := s.pc+4}

theorem at_inst936 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 936) :
    Path engine os.profile a.b [observe a.b.entry 234 s] s (inst936 s) := by
  apply wrapperAt e.geometry (size os _) ⟨234,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨234,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst936
  all_goals try rfl

def inst940 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 1,pc := s.pc+4}

theorem at_inst940 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 940) :
    Path engine os.profile a.b [observe a.b.entry 235 s] s (inst940 s) := by
  apply wrapperAt e.geometry (size os _) ⟨235,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨235,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 1 0 from rfl]
  evaluateScalar inst940
  all_goals try rfl

def inst944 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 0,pc := s.pc+4}

theorem at_inst944 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 944) :
    Path engine os.profile a.b [observe a.b.entry 236 s] s (inst944 s) := by
  apply wrapperAt e.geometry (size os _) ⟨236,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨236,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 2) 0 0 from rfl]
  evaluateScalar inst944
  all_goals try rfl

def inst948 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 1,pc := s.pc+4}

theorem at_inst948 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 948) :
    Path engine os.profile a.b [observe a.b.entry 237 s] s (inst948 s) := by
  apply wrapperAt e.geometry (size os _) ⟨237,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨237,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 1 0 from rfl]
  evaluateScalar inst948
  all_goals try rfl

def inst952 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+124}

theorem at_inst952 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 952) :
    Path engine os.profile a.b [observe a.b.entry 238 s] s (inst952 s) := by
  apply wrapperAt e.geometry (size os _) ⟨238,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨238,by decide⟩ = .b 124 from rfl]
  evaluateScalar inst952
  all_goals try rfl

def inst956 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst956 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 956)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 239 s] s (inst956 s) := by
  apply wrapperAt e.geometry (size os _) ⟨239,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨239,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst956
  all_goals try rfl

def inst960 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551487),pc := s.pc+4}

theorem at_inst960 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 960) :
    Path engine os.profile a.b [observe a.b.entry 240 s] s (inst960 s) := by
  apply wrapperAt e.geometry (size os _) ⟨240,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨240,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551487 from rfl]
  evaluateScalar inst960
  all_goals try rfl

def inst964 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst964 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 964)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 241 s] s (inst964 s) := by
  apply wrapperAt e.geometry (size os _) ⟨241,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨241,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst964
  all_goals try rfl

end Quic.StreamOut.ARM64

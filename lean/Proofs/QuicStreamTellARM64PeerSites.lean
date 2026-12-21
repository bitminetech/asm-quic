import Proofs.QuicStreamTellARM64Completion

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

def inst976 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2176)),pc := s.pc+4}

theorem at_inst976 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 976)
    (access : s.mem.canRead (reg s 19+2176) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 244 s] s (inst976 s) := by
  apply wrapperAt e.geometry (size os _) ⟨244,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨244,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2176) from rfl]
  change s.mem.canRead (s.regs.read 19+2176) 8 = true at access
  simp at access
  evaluateScalar inst976
  all_goals try rfl

def inst980 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+1),pc := s.pc+4}

theorem at_inst980 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 980) :
    Path engine os.profile a.b [observe a.b.entry 245 s] s (inst980 s) := by
  apply wrapperAt e.geometry (size os _) ⟨245,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨245,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false from rfl]
  evaluateScalar inst980
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst984 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2176) (reg s 9),pc := s.pc+4}

theorem at_inst984 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 984)
    (access : s.mem.canWrite (reg s 19+2176) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 246 s] s (inst984 s) := by
  apply wrapperAt e.geometry (size os _) ⟨246,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨246,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 2176) from rfl]
  change s.mem.canWrite (s.regs.read 19+2176) 8 = true at access
  simp at access
  evaluateScalar inst984
  all_goals try rfl

def inst988 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 27+136)),pc := s.pc+4}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 988)
    (access : s.mem.canRead (reg s 27+136) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 247 s] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) ⟨247,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨247,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 27) 136) from rfl]
  change s.mem.canRead (s.regs.read 27+136) 8 = true at access
  simp at access
  evaluateScalar inst988
  all_goals try rfl

def inst992 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10+reg s 9),pc := s.pc+4}

theorem at_inst992 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 992) :
    Path engine os.profile a.b [observe a.b.entry 248 s] s (inst992 s) := by
  apply wrapperAt e.geometry (size os _) ⟨248,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨248,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst992
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst996 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 1152921504606846976,pc := s.pc+4}

theorem at_inst996 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 996) :
    Path engine os.profile a.b [observe a.b.entry 249 s] s (inst996 s) := by
  apply wrapperAt e.geometry (size os _) ⟨249,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨249,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 11) 4096 48 from rfl]
  evaluateScalar inst996
  all_goals try rfl

def inst1000 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst1000 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1000) :
    Path engine os.profile a.b [observe a.b.entry 250 s] s (inst1000 s) := by
  apply wrapperAt e.geometry (size os _) ⟨250,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨250,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst1000
  all_goals try rfl

def inst1004 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (if ConditionHolds .LS s.pstate then reg s 10 else reg s 11),pc := s.pc+4}

theorem at_inst1004 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1004) :
    Path engine os.profile a.b [observe a.b.entry 251 s] s (inst1004 s) := by
  apply wrapperAt e.geometry (size os _) ⟨251,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨251,by decide⟩ = .condSelect .W64 .CSEL (.gpr 10) (.gpr 10) (.gpr 11) .LS from rfl]
  evaluateScalar inst1004
  all_goals try rfl

def inst1008 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 19+2168)),pc := s.pc+4}

theorem at_inst1008 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1008)
    (access : s.mem.canRead (reg s 19+2168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 252 s] s (inst1008 s) := by
  apply wrapperAt e.geometry (size os _) ⟨252,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨252,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 2168) from rfl]
  change s.mem.canRead (s.regs.read 19+2168) 8 = true at access
  simp at access
  evaluateScalar inst1008
  all_goals try rfl

def inst1012 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst1012 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1012) :
    Path engine os.profile a.b [observe a.b.entry 253 s] s (inst1012 s) := by
  apply wrapperAt e.geometry (size os _) ⟨253,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨253,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst1012
  all_goals try rfl

def inst1016 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .LS s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst1016 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1016) :
    Path engine os.profile a.b [observe a.b.entry 254 s] s (inst1016 s) := by
  apply wrapperAt e.geometry (size os _) ⟨254,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨254,by decide⟩ = .bCond .LS 20 from rfl]
  evaluateScalar inst1016
  all_goals try rfl

def inst1020 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2168) (reg s 10),pc := s.pc+4}

theorem at_inst1020 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1020)
    (access : s.mem.canWrite (reg s 19+2168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 255 s] s (inst1020 s) := by
  apply wrapperAt e.geometry (size os _) ⟨255,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨255,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 19) 2168) from rfl]
  change s.mem.canWrite (s.regs.read 19+2168) 8 = true at access
  simp at access
  evaluateScalar inst1020
  all_goals try rfl

def inst1024 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst1024 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1024)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 256 s] s (inst1024 s) := by
  apply wrapperAt e.geometry (size os _) ⟨256,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨256,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst1024
  all_goals try rfl

def inst1028 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 256),pc := s.pc+4}

theorem at_inst1028 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1028) :
    Path engine os.profile a.b [observe a.b.entry 257 s] s (inst1028 s) := by
  apply wrapperAt e.geometry (size os _) ⟨257,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨257,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 256 from rfl]
  evaluateScalar inst1028
  all_goals try rfl

def inst1032 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst1032 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1032)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 258 s] s (inst1032 s) := by
  apply wrapperAt e.geometry (size os _) ⟨258,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨258,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst1032
  all_goals try rfl

end Quic.StreamTell.ARM64

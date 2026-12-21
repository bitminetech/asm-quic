import Proofs.QuicFramesOutARM64AppBack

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

def inst972 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19 - reg s 27),pc := s.pc+4}

theorem at_inst972 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 972) :
    Path engine os.profile a.b [observe a.b.entry 243 s] s (inst972 s) := by
  apply wrapperAt e.geometry (size os _) ⟨243,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨243,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst972
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst976 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst976 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 976)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 244 s] s (inst976 s) := by
  apply wrapperAt e.geometry (size os _) ⟨244,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨244,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst976
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst980 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 s.sp (reg s 9)).write64 (s.sp+8) (reg s 10),pc := s.pc+4}

theorem at_inst980 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 980)
    (al : s.spAligned = true) (lo : s.mem.canWrite s.sp 8 = true)
    (hi : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 245 s] s (inst980 s) := by
  apply wrapperAt e.geometry (size os _) ⟨245,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨245,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 0) from rfl]
  try simp at hi
  evaluateScalar inst980
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst984 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 21),pc := s.pc+4}

theorem at_inst984 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 984) :
    Path engine os.profile a.b [observe a.b.entry 246 s] s (inst984 s) := by
  apply wrapperAt e.geometry (size os _) ⟨246,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨246,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst984
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst988 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 21 &&& 7),pc := s.pc+4}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 988) :
    Path engine os.profile a.b [observe a.b.entry 247 s] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) ⟨247,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨247,by decide⟩ = .logicalImm .W64 .AND (.gpr 10) (.gpr 21) 7 from rfl]
  evaluateScalar inst988
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst992 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 9)).write64 (s.sp+24) (reg s 10),pc := s.pc+4}

theorem at_inst992 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 992)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+16) 8 = true)
    (hi : s.mem.canWrite (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 248 s] s (inst992 s) := by
  apply wrapperAt e.geometry (size os _) ⟨248,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨248,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 16) from rfl]
  have eq : s.sp+16+8 = s.sp+24 := by rw [BitVec.add_assoc];rfl
  change s.mem.canWrite (s.sp+16#64) 8 = true at lo
  change s.mem.canWrite (s.sp+24#64) 8 = true at hi
  change s.sp+16#64+8#64 = s.sp+24#64 at eq
  evaluateScalar inst992
  all_goals try rw [eq]
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst996 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst996 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 996) :
    Path engine os.profile a.b [observe a.b.entry 249 s] s (inst996 s) := by
  apply wrapperAt e.geometry (size os _) ⟨249,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨249,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst996
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1000 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 s.sp,pc := s.pc+4}

theorem at_inst1000 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1000) :
    Path engine os.profile a.b [observe a.b.entry 250 s] s (inst1000 s) := by
  apply wrapperAt e.geometry (size os _) ⟨250,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨250,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst1000
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1004 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 23),pc := s.pc+4}

theorem at_inst1004 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1004) :
    Path engine os.profile a.b [observe a.b.entry 251 s] s (inst1004 s) := by
  apply wrapperAt e.geometry (size os _) ⟨251,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨251,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst1004
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1008 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 21 &&& 18446744073709551608),pc := s.pc+4}

theorem at_inst1008 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1008) :
    Path engine os.profile a.b [observe a.b.entry 252 s] s (inst1008 s) := by
  apply wrapperAt e.geometry (size os _) ⟨252,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨252,by decide⟩ = .logicalImm .W64 .AND (.gpr 3) (.gpr 21) 18446744073709551608 from rfl]
  evaluateScalar inst1008
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1012 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+32),pc := s.pc+4}

theorem at_inst1012 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1012) :
    Path engine os.profile a.b [observe a.b.entry 253 s] s (inst1012 s) := by
  apply wrapperAt e.geometry (size os _) ⟨253,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨253,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 32 false from rfl]
  evaluateScalar inst1012
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1020 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+32)),pc := s.pc+4}

theorem at_inst1020 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1020)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 255 s] s (inst1020 s) := by
  apply wrapperAt e.geometry (size os _) ⟨255,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨255,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 32) from rfl]
  change s.mem.canRead (s.sp + 32#64) 8 = true at access
  evaluateScalar inst1020
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

def inst1024 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+reg s 9),pc := s.pc+4}

theorem at_inst1024 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1024) :
    Path engine os.profile a.b [observe a.b.entry 256 s] s (inst1024 s) := by
  apply wrapperAt e.geometry (size os _) ⟨256,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨256,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst1024
  all_goals try rfl
  all_goals congr 1 <;> bv_decide

end Quic.FramesOut.ARM64

import Proofs.QuicAppFramesARM64WriterPair

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst824 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 0-reg s 27),pc := s.pc+4}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 824) :
    Path engine os.profile a.b [observe a.b.entry 206 s] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨206,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨206,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 0) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst824
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 19-reg s 27),pc := s.pc+4}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 828) :
    Path engine os.profile a.b [observe a.b.entry 207 s] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨207,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨207,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst828
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst832 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp) (reg s 9)).write64 (s.sp+8) (reg s 10),pc := s.pc+4}

theorem at_inst832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 832)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp) 8 = true)
    (hi : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 208 s] s (inst832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨208,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨208,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 0) from rfl]
  try simp at hi
  evaluateScalar inst832
  all_goals try rfl

def inst836 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26) 8 = true at access
  simp at access
  evaluateScalar inst836
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst840
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst844 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 9)).write64 (s.sp+16+8) (reg s 10),pc := s.pc+4}

theorem at_inst844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+16) 8 = true)
    (hi : s.mem.canWrite (s.sp+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (inst844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 16) from rfl]
  try simp at hi
  simp at lo
  evaluateScalar inst844
  all_goals try rfl

def inst848 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21 &&& 7),pc := s.pc+4}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 848) :
    Path engine os.profile a.b [observe a.b.entry 212 s] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨212,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨212,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 21) 7 from rfl]
  evaluateScalar inst848
  all_goals try rfl

def inst852 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 9),pc := s.pc+4}

theorem at_inst852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 852)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 213 s] s (inst852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨213,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨213,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 32) from rfl]
  simp at lo
  evaluateScalar inst852
  all_goals try rfl

def inst856 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 856) :
    Path engine os.profile a.b [observe a.b.entry 214 s] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨214,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨214,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst856
  all_goals try rfl

def inst860 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+0),pc := s.pc+4}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 860) :
    Path engine os.profile a.b [observe a.b.entry 215 s] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨215,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨215,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst860
  all_goals try rfl

def inst864 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 23),pc := s.pc+4}

theorem at_inst864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (inst864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst864
  all_goals try rfl

def inst868 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 21 &&& (-8)),pc := s.pc+4}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .logicalImm .W64 .AND (.gpr 3) (.gpr 21) 18446744073709551608 from rfl]
  evaluateScalar inst868
  all_goals try rfl

def inst872 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+40),pc := s.pc+4}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 40 false from rfl]
  evaluateScalar inst872
  rw [BitVec.add_comm]
  all_goals try rfl

def inst880 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+40)),pc := s.pc+4}

theorem at_inst880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (inst880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 40) from rfl]
  simp at access
  evaluateScalar inst880
  all_goals try rfl

def inst884 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+reg s 9),pc := s.pc+4}

theorem at_inst884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (inst884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst884
  rw [BitVec.add_comm]
  all_goals try rfl

def inst888 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-120)}

theorem at_inst888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (inst888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .b (-120) from rfl]
  evaluateScalar inst888
  all_goals try rfl

end Quic.AppFrames.ARM64

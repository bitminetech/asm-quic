import Proofs.QuicTPReadARM64Begin

namespace Quic.TPRead.ARM64

open Arm64
open Quic.Baseline Quic.TPRead.Registered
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

def init1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 29 s.sp, pc := s.pc+4}

theorem atInit1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 4) :
    Path engine os.profile a.b [observe a.b.entry 1 s] s (init1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨1,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨1,by decide⟩ = .addSubImm .W64 .ADD (.gpr 29) .sp 0 false from rfl]
  evaluateScalar init1
  all_goals try rfl

def init2 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem atInit2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 8)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+16) 8 = true)
    (hi : s.mem.canWrite (s.sp+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 2 s] s (init2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨2,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨2,by decide⟩ = .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16) from rfl]
  simp at lo
  simp at hi
  evaluateScalar init2
  all_goals try rfl

def init3 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem atInit3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 12)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 3 s] s (init3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨3,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨3,by decide⟩ = .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar init3
  all_goals try rfl

def init4 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem atInit4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 16)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+48) 8 = true)
    (hi : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 4 s] s (init4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨4,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨4,by decide⟩ = .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48) from rfl]
  simp at lo
  simp at hi
  evaluateScalar init4
  all_goals try rfl

def init5 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem atInit5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 20)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+64) 8 = true)
    (hi : s.mem.canWrite (s.sp+64+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 5 s] s (init5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨5,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨5,by decide⟩ = .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64) from rfl]
  simp at lo
  simp at hi
  evaluateScalar init5
  all_goals try rfl

def init6 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem atInit6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 24)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+80) 8 = true)
    (hi : s.mem.canWrite (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 6 s] s (init6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨6,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨6,by decide⟩ = .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80) from rfl]
  simp at lo
  simp at hi
  evaluateScalar init6
  all_goals try rfl

def init7 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0), pc := s.pc+4}

theorem atInit7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 28) :
    Path engine os.profile a.b [observe a.b.entry 7 s] s (init7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨7,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨7,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar init7
  all_goals try rfl

def init8 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 22 (reg s 1), pc := s.pc+4}

theorem atInit8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 32) :
    Path engine os.profile a.b [observe a.b.entry 8 s] s (init8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨8,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨8,by decide⟩ = .logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar init8
  all_goals try rfl

def init9 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 0, pc := s.pc+4}

theorem atInit9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 36) :
    Path engine os.profile a.b [observe a.b.entry 9 s] s (init9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨9,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨9,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 23) 0 0 from rfl]
  evaluateScalar init9
  all_goals try rfl

def init10 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) 0, pc := s.pc+4}

theorem atInit10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 40)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 10 s] s (init10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨10,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨10,by decide⟩ = .str .X64 .xzr (.Offset .sp 160) from rfl]
  simp at lo
  evaluateScalar init10
  all_goals try rfl

def init11 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 65527, pc := s.pc+4}

theorem atInit11 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 44) :
    Path engine os.profile a.b [observe a.b.entry 11 s] s (init11 s) := by
  apply wrapperAt e.geometry (size os _) ⟨11,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨11,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 65527 0 from rfl]
  evaluateScalar init11
  all_goals try rfl

def init12 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+168) (reg s 9), pc := s.pc+4}

theorem atInit12 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 48)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 12 s] s (init12 s) := by
  apply wrapperAt e.geometry (size os _) ⟨12,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨12,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 168) from rfl]
  simp at lo
  evaluateScalar init12
  all_goals try rfl

def init13 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+176) 0, pc := s.pc+4}

theorem atInit13 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 52)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+176) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 13 s] s (init13 s) := by
  apply wrapperAt e.geometry (size os _) ⟨13,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨13,by decide⟩ = .str .X64 .xzr (.Offset .sp 176) from rfl]
  simp at lo
  evaluateScalar init13
  all_goals try rfl

def init14 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+184) 0, pc := s.pc+4}

theorem atInit14 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 56)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+184) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 14 s] s (init14 s) := by
  apply wrapperAt e.geometry (size os _) ⟨14,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨14,by decide⟩ = .str .X64 .xzr (.Offset .sp 184) from rfl]
  simp at lo
  evaluateScalar init14
  all_goals try rfl

def init15 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+192) 0, pc := s.pc+4}

theorem atInit15 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 60)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+192) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 15 s] s (init15 s) := by
  apply wrapperAt e.geometry (size os _) ⟨15,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨15,by decide⟩ = .str .X64 .xzr (.Offset .sp 192) from rfl]
  simp at lo
  evaluateScalar init15
  all_goals try rfl

def init16 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+200) 0, pc := s.pc+4}

theorem atInit16 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 64)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+200) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 16 s] s (init16 s) := by
  apply wrapperAt e.geometry (size os _) ⟨16,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨16,by decide⟩ = .str .X64 .xzr (.Offset .sp 200) from rfl]
  simp at lo
  evaluateScalar init16
  all_goals try rfl

def init17 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 3, pc := s.pc+4}

theorem atInit17 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 68) :
    Path engine os.profile a.b [observe a.b.entry 17 s] s (init17 s) := by
  apply wrapperAt e.geometry (size os _) ⟨17,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨17,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 3 0 from rfl]
  evaluateScalar init17
  all_goals try rfl

def init18 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+208) (reg s 9), pc := s.pc+4}

theorem atInit18 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 72)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 18 s] s (init18 s) := by
  apply wrapperAt e.geometry (size os _) ⟨18,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨18,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 208) from rfl]
  simp at lo
  evaluateScalar init18
  all_goals try rfl

def init19 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 25000, pc := s.pc+4}

theorem atInit19 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (init19 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 25000 0 from rfl]
  evaluateScalar init19
  all_goals try rfl

def init20 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+216) (reg s 9), pc := s.pc+4}

theorem atInit20 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (init20 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 216) from rfl]
  simp at lo
  evaluateScalar init20
  all_goals try rfl

def init21 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 2, pc := s.pc+4}

theorem atInit21 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (init21 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 2 0 from rfl]
  evaluateScalar init21
  all_goals try rfl

def init22 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+224) (reg s 9), pc := s.pc+4}

theorem atInit22 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+224) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (init22 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 224) from rfl]
  simp at lo
  evaluateScalar init22
  all_goals try rfl

end Quic.TPRead.ARM64

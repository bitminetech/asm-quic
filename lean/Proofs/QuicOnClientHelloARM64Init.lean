import Proofs.QuicOnClientHelloARM64Begin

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
  {s with sp := s.sp - 64, pc := s.pc+4}

theorem atInit7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 28) :
    Path engine os.profile a.b [observe a.b.entry 7 s] s (init7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨7,by decide⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨7,by decide⟩ = .addSubImm .W64 .SUB .sp .sp 64 false from rfl]
  evaluateScalar init7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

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

end Quic.OnClientHello.ARM64

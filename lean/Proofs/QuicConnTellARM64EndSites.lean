import Proofs.QuicConnTellARM64Epilogue

namespace Quic.ConnTell.ARM64

open Arm64
open Quic.Baseline Quic.ConnTell.Registered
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

def inst600 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+24)),pc := s.pc+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600)
    (access : s.mem.canRead (reg s 19+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+24) (reg s 9),pc := s.pc+4}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604)
    (access : s.mem.canWrite (reg s 20+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst604
  all_goals try rfl

def inst608 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+88)),pc := s.pc+4}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608)
    (access : s.mem.canRead (reg s 19+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 88) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst608
  all_goals try rfl

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+32) (reg s 9),pc := s.pc+4}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612)
    (access : s.mem.canWrite (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst612
  all_goals try rfl

def inst616 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+80)),pc := s.pc+4}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616)
    (access : s.mem.canRead (reg s 19+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 80) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst616
  all_goals try rfl

def inst620 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+40) (reg s 9),pc := s.pc+4}

theorem at_inst620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620)
    (access : s.mem.canWrite (reg s 20+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (inst620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 40) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst620
  all_goals try rfl

def inst624 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (inst624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst624
  all_goals try rfl

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 0xfffffffffffffffb),pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 0xfffffffffffffffb from rfl]
  evaluateScalar inst628
  all_goals try rfl

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst632
  all_goals try rfl

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst636
  all_goals try rfl

end Quic.ConnTell.ARM64

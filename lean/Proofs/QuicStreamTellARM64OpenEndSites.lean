import Proofs.QuicStreamTellARM64OpeningHandles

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

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+40)),pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208)
    (access : s.mem.canRead (reg s 20+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 40) from rfl]
  change s.mem.canRead (s.regs.read 20+40) 8 = true at access
  simp at access
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 21+32) (reg s 9),pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212)
    (access : s.mem.canWrite (reg s 21+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 21) 32) from rfl]
  change s.mem.canWrite (s.regs.read 21+32) 8 = true at access
  simp at access
  evaluateScalar inst212
  all_goals try rfl

def inst216 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551613),pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551613 from rfl]
  evaluateScalar inst220
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst224
  all_goals try rfl

end Quic.StreamTell.ARM64

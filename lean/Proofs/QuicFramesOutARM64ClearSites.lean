import Proofs.QuicFramesOutARM64CloseChoice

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

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst548
  all_goals try rfl

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551103),pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551103 from rfl]
  evaluateScalar inst552
  all_goals try rfl

def inst556 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst556
  all_goals try rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+600}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .b 600 from rfl]
  evaluateScalar inst560
  all_goals try rfl

end Quic.FramesOut.ARM64

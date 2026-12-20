import Proofs.QuicOnClientHelloRemember
import Proofs.QuicOnClientHelloARM64Arrive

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

def inst1852 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 4 then {s with pc := s.pc+120} else {s with pc := s.pc+4}

theorem at_inst1852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1852) :
    Path engine os.profile a.b [observe a.b.entry 463 s] s (inst1852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨463,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨463,by decide⟩ = .tbz .W32 true (.gpr 23) 4 120 from rfl]
  evaluateScalar inst1852
  all_goals try rfl

def inst1856 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+40) (reg s 0)).write64 (s.sp+40+8) (reg s 21),pc := s.pc+4}

theorem at_inst1856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1856)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+40) 8 = true)
    (hi : s.mem.canWrite (s.sp+40+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 464 s] s (inst1856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨464,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨464,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 21) (.Offset .sp 40) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst1856
  all_goals try rfl

def inst1860 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 16),pc := s.pc+4}

theorem at_inst1860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1860) :
    Path engine os.profile a.b [observe a.b.entry 465 s] s (inst1860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨465,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨465,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 16 from rfl]
  evaluateScalar inst1860
  all_goals try rfl

def inst1864 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-1204)}

theorem at_inst1864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1864) :
    Path engine os.profile a.b [observe a.b.entry 466 s] s (inst1864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨466,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨466,by decide⟩ = .b (-1204) from rfl]
  evaluateScalar inst1864
  all_goals try rfl

end Quic.OnClientHello.ARM64

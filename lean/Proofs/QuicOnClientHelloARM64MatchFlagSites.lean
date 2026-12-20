import Proofs.QuicOnClientHelloARM64CheckSignature
import Proofs.QuicOnClientHelloARM64CheckALPN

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

def inst1752 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 4),pc := s.pc+4}

theorem at_inst1752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1752) :
    Path engine os.profile a.b [observe a.b.entry 438 s] s (inst1752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨438,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨438,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 4 from rfl]
  evaluateScalar inst1752
  all_goals try rfl

def inst1756 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-1096)}

theorem at_inst1756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1756) :
    Path engine os.profile a.b [observe a.b.entry 439 s] s (inst1756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨439,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨439,by decide⟩ = .b (-1096) from rfl]
  evaluateScalar inst1756
  all_goals try rfl

def inst1844 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 8),pc := s.pc+4}

theorem at_inst1844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1844) :
    Path engine os.profile a.b [observe a.b.entry 461 s] s (inst1844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨461,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨461,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 8 from rfl]
  evaluateScalar inst1844
  all_goals try rfl

def inst1848 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-1188)}

theorem at_inst1848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1848) :
    Path engine os.profile a.b [observe a.b.entry 462 s] s (inst1848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨462,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨462,by decide⟩ = .b (-1188) from rfl]
  evaluateScalar inst1848
  all_goals try rfl

end Quic.OnClientHello.ARM64

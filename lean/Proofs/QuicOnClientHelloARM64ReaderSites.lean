import Proofs.QuicOnClientHelloARM64Prepare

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

def inst1944 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (s.mem.read64 (s.sp+40))).write 1 (s.mem.read64 (s.sp+40+8)), pc := s.pc+4}

theorem at_inst1944 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1944)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+40) 8 = true)
    (hi : s.mem.canRead (s.sp+40+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 486 s] s (inst1944 s) := by
  apply wrapperAt e.geometry (size os _) ⟨486,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨486,by decide⟩ = .ldp .W64 false (.gpr 0) (.gpr 1) (.Offset .sp 40) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar inst1944
  all_goals try rfl

def inst1948 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-9612)}

theorem at_inst1948 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1948) :
    Path engine os.profile a.b [observe a.b.entry 487 s] s (inst1948 s) := by
  apply wrapperAt e.geometry (size os _) ⟨487,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨487,by decide⟩ = .bl (-9612) from rfl]
  evaluateScalar inst1948
  all_goals try rfl

end Quic.OnClientHello.ARM64

import Proofs.QuicPacketBuildARM64Front

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc1,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 23+24)),pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444)
    (access : s.mem.canRead (reg s 23+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 24) from rfl]
  change s.mem.canRead (s.regs.read 23#5+24#64) 8 = true at access
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (((rev32_64 (((reg s 9).setWidth 32).setWidth 64)).setWidth 32).setWidth 64),pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .dataProc1 .W32 .REV (.gpr 9) (.gpr 9) from rfl]
  evaluateScalar inst448
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+4),mem := s.mem.write32 (reg s 24) ((reg s 9).setWidth 32),pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452)
    (access : s.mem.canWrite (reg s 24) 4 = true) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .str .W32 (.gpr 9) (.PostIndex (.gpr 24) 4) from rfl]
  change s.mem.canWrite (s.regs.read 24#5) 4 = true at access
  evaluateScalar inst452
  all_goals try rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 24-reg s 21),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 24) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst456
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 23+8) (reg s 9),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460)
    (access : s.mem.canWrite (reg s 23+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 23) 8) from rfl]
  change s.mem.canWrite (s.regs.read 23#5 + 8#64) 8 = true at access
  evaluateScalar inst460
  all_goals try rfl

end Quic.PacketBuild.ARM64

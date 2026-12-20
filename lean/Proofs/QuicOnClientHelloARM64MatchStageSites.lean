import Proofs.QuicOnClientHelloScratchCopy
import Proofs.QuicOnClientHelloARM64MatchSize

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

def inst1680 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 s.sp (reg s 9),pc := s.pc+4}

theorem at_inst1680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1680)
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 420 s] s (inst1680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨420,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨420,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst1680
  all_goals try rfl

def inst1684 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1684) :
    Path engine os.profile a.b [observe a.b.entry 421 s] s (inst1684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨421,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨421,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 10) 8024 0 from rfl]
  evaluateScalar inst1684
  all_goals try rfl

def inst1688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1688) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 422 s] s (inst1688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨422,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨422,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 16 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1688
  all_goals try rfl

def inst1692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1692) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 423 s] s (inst1692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨423,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨423,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 32 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1692
  all_goals try rfl

def inst1696 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1696 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1696) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 424 s] s (inst1696 s) := by
  apply wrapperAt e.geometry (size os _) ⟨424,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨424,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 48 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1696
  all_goals try rfl

def inst1700 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 28 + reg s 10),pc := s.pc+4}

theorem at_inst1700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1700) :
    Path engine os.profile a.b [observe a.b.entry 425 s] s (inst1700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨425,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨425,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 28) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1700
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst1704 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 10),pc := s.pc+4}

theorem at_inst1704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1704) :
    Path engine os.profile a.b [observe a.b.entry 426 s] s (inst1704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨426,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨426,by decide⟩ = .logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1704
  all_goals try rfl

def inst1772 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 s.sp (reg s 9),pc := s.pc+4}

theorem at_inst1772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1772)
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 443 s] s (inst1772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨443,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨443,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst1772
  all_goals try rfl

def inst1776 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1776) :
    Path engine os.profile a.b [observe a.b.entry 444 s] s (inst1776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨444,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨444,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 10) 8024 0 from rfl]
  evaluateScalar inst1776
  all_goals try rfl

def inst1780 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1780) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 445 s] s (inst1780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨445,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨445,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 16 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1780
  all_goals try rfl

def inst1784 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1784) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 446 s] s (inst1784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨446,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨446,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 32 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1784
  all_goals try rfl

def inst1788 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst1788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1788) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 447 s] s (inst1788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨447,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨447,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 48 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst1788
  all_goals try rfl

def inst1792 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 28 + reg s 10),pc := s.pc+4}

theorem at_inst1792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1792) :
    Path engine os.profile a.b [observe a.b.entry 448 s] s (inst1792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨448,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨448,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 28) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1792
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst1796 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 10),pc := s.pc+4}

theorem at_inst1796 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1796) :
    Path engine os.profile a.b [observe a.b.entry 449 s] s (inst1796 s) := by
  apply wrapperAt e.geometry (size os _) ⟨449,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨449,by decide⟩ = .logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1796
  all_goals try rfl

end Quic.OnClientHello.ARM64

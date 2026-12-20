import Proofs.QuicOnClientHelloSelection
import Proofs.QuicOnClientHelloARM64Required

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

private theorem difference (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
  rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]

def inst1892 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 26) (~~~29#64) true).2,pc := s.pc+4}

theorem at_inst1892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1892) :
    Path engine os.profile a.b [observe a.b.entry 473 s] s (inst1892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨473,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨473,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 26) 29 false from rfl]
  evaluateScalar inst1892
  all_goals try rfl

def inst1896 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 32,pc := s.pc+4}

theorem at_inst1896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1896) :
    Path engine os.profile a.b [observe a.b.entry 474 s] s (inst1896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨474,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨474,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 25) 32 0 from rfl]
  evaluateScalar inst1896
  all_goals try rfl

def inst1900 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 65,pc := s.pc+4}

theorem at_inst1900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1900) :
    Path engine os.profile a.b [observe a.b.entry 475 s] s (inst1900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨475,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨475,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 65 0 from rfl]
  evaluateScalar inst1900
  all_goals try rfl

def inst1924 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 0,pc := s.pc+4}

theorem at_inst1924 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1924) :
    Path engine os.profile a.b [observe a.b.entry 481 s] s (inst1924 s) := by
  apply wrapperAt e.geometry (size os _) ⟨481,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨481,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 25) 0 0 from rfl]
  evaluateScalar inst1924
  all_goals try rfl

def inst1928 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 29,pc := s.pc+4}

theorem at_inst1928 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1928) :
    Path engine os.profile a.b [observe a.b.entry 482 s] s (inst1928 s) := by
  apply wrapperAt e.geometry (size os _) ⟨482,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨482,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 26) 29 0 from rfl]
  evaluateScalar inst1928
  all_goals try rfl

def inst1936 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 23,pc := s.pc+4}

theorem at_inst1936 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1936) :
    Path engine os.profile a.b [observe a.b.entry 484 s] s (inst1936 s) := by
  apply wrapperAt e.geometry (size os _) ⟨484,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨484,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 26) 23 0 from rfl]
  evaluateScalar inst1936
  all_goals try rfl

def inst1904 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (if ConditionHolds .EQ s.pstate then reg s 25 else reg s 9),pc := s.pc+4}

theorem at_inst1904 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1904) :
    Path engine os.profile a.b [observe a.b.entry 476 s] s (inst1904 s) := by
  apply wrapperAt e.geometry (size os _) ⟨476,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨476,by decide⟩ = .condSelect .W64 .CSEL (.gpr 25) (.gpr 25) (.gpr 9) .EQ from rfl]
  evaluateScalar inst1904
  all_goals try rfl

def inst1908 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24 - reg s 27),pc := s.pc+4}

theorem at_inst1908 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1908) :
    Path engine os.profile a.b [observe a.b.entry 477 s] s (inst1908 s) := by
  apply wrapperAt e.geometry (size os _) ⟨477,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨477,by decide⟩ = .addSubShift .W64 .SUB (.gpr 24) (.gpr 24) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst1908
  all_goals try rw [difference]
  all_goals try rfl

def inst1912 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+32}

theorem at_inst1912 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1912) :
    Path engine os.profile a.b [observe a.b.entry 478 s] s (inst1912 s) := by
  apply wrapperAt e.geometry (size os _) ⟨478,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨478,by decide⟩ = .b 32 from rfl]
  evaluateScalar inst1912
  all_goals try rfl

def inst1916 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+16)),pc := s.pc+4}

theorem at_inst1916 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1916)
    (access : s.mem.canRead (reg s 20+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 479 s] s (inst1916 s) := by
  apply wrapperAt e.geometry (size os _) ⟨479,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨479,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 16) from rfl]
  change s.mem.canRead (s.regs.read 20+16) 8 = true at access
  simp at access
  evaluateScalar inst1916
  all_goals try rfl

def inst1920 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+60}

theorem at_inst1920 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1920) :
    Path engine os.profile a.b [observe a.b.entry 480 s] s (inst1920 s) := by
  apply wrapperAt e.geometry (size os _) ⟨480,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨480,by decide⟩ = .cbz .W64 true (.gpr 9) 60 from rfl]
  evaluateScalar inst1920
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.OnClientHello.ARM64

import Proofs.QuicOnClientHelloARM64Epilogue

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

def inst40 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 0,pc := s.pc+4}

theorem at_inst40 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 40) :
    Path engine os.profile a.b [observe a.b.entry 10 s] s (inst40 s) := by
  apply wrapperAt e.geometry (size os _) ⟨10,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨10,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 0 0 from rfl]
  evaluateScalar inst40
  all_goals try rfl

def inst44 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 0,pc := s.pc+4}

theorem at_inst44 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 44) :
    Path engine os.profile a.b [observe a.b.entry 11 s] s (inst44 s) := by
  apply wrapperAt e.geometry (size os _) ⟨11,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨11,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 26) 0 0 from rfl]
  evaluateScalar inst44
  all_goals try rfl

def inst48 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 1 - reg s 0),pstate := (AddWithCarry64 (reg s 1) (~~~reg s 0) true).2,pc := s.pc+4}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 48) :
    Path engine os.profile a.b [observe a.b.entry 12 s] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) ⟨12,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨12,by decide⟩ = .addSubShift .W64 .SUBS (.gpr 2) (.gpr 1) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst48
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst52 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+1920} else {s with pc := s.pc+4}

theorem at_inst52 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 52) :
    Path engine os.profile a.b [observe a.b.entry 13 s] s (inst52 s) := by
  apply wrapperAt e.geometry (size os _) ⟨13,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨13,by decide⟩ = .bCond .CC 1920 from rfl]
  evaluateScalar inst52
  all_goals try rfl

def inst56 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~2#64) true).2,pc := s.pc+4}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 56) :
    Path engine os.profile a.b [observe a.b.entry 14 s] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) ⟨14,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨14,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 2) 2 false from rfl]
  evaluateScalar inst56
  all_goals try rfl

def inst60 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+1912} else {s with pc := s.pc+4}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 60) :
    Path engine os.profile a.b [observe a.b.entry 15 s] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) ⟨15,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨15,by decide⟩ = .bCond .CC 1912 from rfl]
  evaluateScalar inst60
  all_goals try rfl

def inst1972 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 306,pc := s.pc+4}

theorem at_inst1972 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1972) :
    Path engine os.profile a.b [observe a.b.entry 493 s] s (inst1972 s) := by
  apply wrapperAt e.geometry (size os _) ⟨493,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨493,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 306 0 from rfl]
  evaluateScalar inst1972
  all_goals try rfl

def inst1976 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+48}

theorem at_inst1976 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1976) :
    Path engine os.profile a.b [observe a.b.entry 494 s] s (inst1976 s) := by
  apply wrapperAt e.geometry (size os _) ⟨494,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨494,by decide⟩ = .b 48 from rfl]
  evaluateScalar inst1976
  all_goals try rfl

def inst1980 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 303,pc := s.pc+4}

theorem at_inst1980 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1980) :
    Path engine os.profile a.b [observe a.b.entry 495 s] s (inst1980 s) := by
  apply wrapperAt e.geometry (size os _) ⟨495,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨495,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 303 0 from rfl]
  evaluateScalar inst1980
  all_goals try rfl

def inst1984 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+40}

theorem at_inst1984 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1984) :
    Path engine os.profile a.b [observe a.b.entry 496 s] s (inst1984 s) := by
  apply wrapperAt e.geometry (size os _) ⟨496,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨496,by decide⟩ = .b 40 from rfl]
  evaluateScalar inst1984
  all_goals try rfl

def inst1988 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 326,pc := s.pc+4}

theorem at_inst1988 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1988) :
    Path engine os.profile a.b [observe a.b.entry 497 s] s (inst1988 s) := by
  apply wrapperAt e.geometry (size os _) ⟨497,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨497,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 326 0 from rfl]
  evaluateScalar inst1988
  all_goals try rfl

def inst1992 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+32}

theorem at_inst1992 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1992) :
    Path engine os.profile a.b [observe a.b.entry 498 s] s (inst1992 s) := by
  apply wrapperAt e.geometry (size os _) ⟨498,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨498,by decide⟩ = .b 32 from rfl]
  evaluateScalar inst1992
  all_goals try rfl

def inst1996 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 296,pc := s.pc+4}

theorem at_inst1996 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1996) :
    Path engine os.profile a.b [observe a.b.entry 499 s] s (inst1996 s) := by
  apply wrapperAt e.geometry (size os _) ⟨499,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨499,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 296 0 from rfl]
  evaluateScalar inst1996
  all_goals try rfl

def inst2000 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+24}

theorem at_inst2000 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2000) :
    Path engine os.profile a.b [observe a.b.entry 500 s] s (inst2000 s) := by
  apply wrapperAt e.geometry (size os _) ⟨500,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨500,by decide⟩ = .b 24 from rfl]
  evaluateScalar inst2000
  all_goals try rfl

def inst2004 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 376,pc := s.pc+4}

theorem at_inst2004 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2004) :
    Path engine os.profile a.b [observe a.b.entry 501 s] s (inst2004 s) := by
  apply wrapperAt e.geometry (size os _) ⟨501,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨501,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 376 0 from rfl]
  evaluateScalar inst2004
  all_goals try rfl

def inst2008 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+16}

theorem at_inst2008 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2008) :
    Path engine os.profile a.b [observe a.b.entry 502 s] s (inst2008 s) := by
  apply wrapperAt e.geometry (size os _) ⟨502,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨502,by decide⟩ = .b 16 from rfl]
  evaluateScalar inst2008
  all_goals try rfl

def inst2012 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 10,pc := s.pc+4}

theorem at_inst2012 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2012) :
    Path engine os.profile a.b [observe a.b.entry 503 s] s (inst2012 s) := by
  apply wrapperAt e.geometry (size os _) ⟨503,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨503,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 10 0 from rfl]
  evaluateScalar inst2012
  all_goals try rfl

def inst2016 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem at_inst2016 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2016) :
    Path engine os.profile a.b [observe a.b.entry 504 s] s (inst2016 s) := by
  apply wrapperAt e.geometry (size os _) ⟨504,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨504,by decide⟩ = .b 8 from rfl]
  evaluateScalar inst2016
  all_goals try rfl

def inst2020 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 365,pc := s.pc+4}

theorem at_inst2020 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 2020) :
    Path engine os.profile a.b [observe a.b.entry 505 s] s (inst2020 s) := by
  apply wrapperAt e.geometry (size os _) ⟨505,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨505,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 365 0 from rfl]
  evaluateScalar inst2020
  all_goals try rfl

end Quic.OnClientHello.ARM64

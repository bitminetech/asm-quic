import Proofs.QuicStreamOutARM64Prime

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst112
  all_goals try rfl

def inst116 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 512).msb,z := (reg s 9 &&& 512) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 512 from rfl]
  evaluateScalar inst116
  all_goals try rfl

def inst120 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+256} else {s with pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .bCond .EQ 256 from rfl]
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst124
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst128 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(25#64)) true).2,pc := s.pc+4}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 128) :
    Path engine os.profile a.b [observe a.b.entry 32 s] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨32,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨32,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 25 false from rfl]
  evaluateScalar inst128
  all_goals try rfl

def inst132 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+244} else {s with pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .bCond .CC 244 from rfl]
  evaluateScalar inst132
  all_goals try rfl

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst376
  all_goals try rfl

def inst380 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 1024).msb,z := (reg s 9 &&& 1024) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 1024 from rfl]
  evaluateScalar inst380
  all_goals try rfl

def inst384 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+208} else {s with pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .bCond .EQ 208 from rfl]
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst388
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(17#64)) true).2,pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 17 false from rfl]
  evaluateScalar inst392
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .bCond .CC 196 from rfl]
  evaluateScalar inst396
  all_goals try rfl

def inst592 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst592
  all_goals try rfl

def inst596 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 4096).msb,z := (reg s 9 &&& 4096) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (inst596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 4096 from rfl]
  evaluateScalar inst596
  all_goals try rfl

def inst600 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+216} else {s with pc := s.pc+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .bCond .EQ 216 from rfl]
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 256).msb,z := (reg s 9 &&& 256) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 256 from rfl]
  evaluateScalar inst604
  all_goals try rfl

def inst608 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .bCond .NE 196 from rfl]
  evaluateScalar inst608
  all_goals try rfl

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst612
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst616 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(17#64)) true).2,pc := s.pc+4}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 17 false from rfl]
  evaluateScalar inst616
  all_goals try rfl

def inst620 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem at_inst620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (inst620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .bCond .CC 196 from rfl]
  evaluateScalar inst620
  all_goals try rfl

end Quic.StreamOut.ARM64

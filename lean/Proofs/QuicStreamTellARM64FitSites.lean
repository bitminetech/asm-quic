import Proofs.QuicStreamTellARM64QueryRoom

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

def inst116 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  change s.mem.canRead (s.sp + 96#64) 8 = true at access
  evaluateScalar inst116
  all_goals try rfl

def inst120 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(40#64)) true).2,pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 40 false from rfl]
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+940} else {s with pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .bCond .CC 940 from rfl]
  evaluateScalar inst124
  all_goals try rfl

def inst284 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 284)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 71 s] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) ⟨71,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨71,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  change s.mem.canRead (s.sp + 96#64) 8 = true at access
  evaluateScalar inst284
  all_goals try rfl

def inst288 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(40#64)) true).2,pc := s.pc+4}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 288) :
    Path engine os.profile a.b [observe a.b.entry 72 s] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) ⟨72,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨72,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 40 false from rfl]
  evaluateScalar inst288
  all_goals try rfl

def inst292 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+772} else {s with pc := s.pc+4}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 292) :
    Path engine os.profile a.b [observe a.b.entry 73 s] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨73,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨73,by decide⟩ = .bCond .CC 772 from rfl]
  evaluateScalar inst292
  all_goals try rfl

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  change s.mem.canRead (s.sp + 96#64) 8 = true at access
  evaluateScalar inst576
  all_goals try rfl

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(24#64)) true).2,pc := s.pc+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 24 false from rfl]
  evaluateScalar inst580
  all_goals try rfl

def inst584 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+480} else {s with pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .bCond .CC 480 from rfl]
  evaluateScalar inst584
  all_goals try rfl

def inst696 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 696)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 174 s] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) ⟨174,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨174,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  change s.mem.canRead (s.sp + 96#64) 8 = true at access
  evaluateScalar inst696
  all_goals try rfl

def inst700 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(32#64)) true).2,pc := s.pc+4}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 32 false from rfl]
  evaluateScalar inst700
  all_goals try rfl

def inst704 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+360} else {s with pc := s.pc+4}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .bCond .CC 360 from rfl]
  evaluateScalar inst704
  all_goals try rfl

def inst828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 828)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 207 s] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨207,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨207,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  change s.mem.canRead (s.sp + 96#64) 8 = true at access
  evaluateScalar inst828
  all_goals try rfl

def inst832 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(32#64)) true).2,pc := s.pc+4}

theorem at_inst832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 832) :
    Path engine os.profile a.b [observe a.b.entry 208 s] s (inst832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨208,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨208,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 32 false from rfl]
  evaluateScalar inst832
  all_goals try rfl

def inst836 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+228} else {s with pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .bCond .CC 228 from rfl]
  evaluateScalar inst836
  all_goals try rfl

theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

end Quic.StreamTell.ARM64

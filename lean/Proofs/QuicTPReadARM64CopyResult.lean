import Proofs.QuicTPReadARM64CopyTail

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def commitOp0 (s : Arm64.State) : Arm64.State :=
  if ((reg s 23).setWidth 32).getLsbD 2 then {s with pc := s.pc+4} else {s with pc := s.pc+24}

theorem commitOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1152) :
    Path engine os.profile a.b [observe a.b.entry 288 s] s (commitOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨288,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨288,by decide⟩ = .tbz .W32 false (.gpr 23) 2 24 from rfl]
  evaluateScalar commitOp0
  all_goals split <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true]
  all_goals try rfl

def commitOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+232))).write 10 (s.mem.read64 (s.sp+232+8)),pc := s.pc+4}

theorem commitOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1156)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+232) 8 = true)
    (hi : s.mem.canRead (s.sp+232+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 289 s] s (commitOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨289,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨289,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 232) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar commitOp1
  all_goals try rfl

def commitOp2 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 19+144) (reg s 9)).write64 (reg s 19+144+8) (reg s 10),pc := s.pc+4}

theorem commitOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1160)
    (lo : s.mem.canWrite (reg s 19+144) 8 = true) (hi : s.mem.canWrite (reg s 19+144+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 290 s] s (commitOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨290,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨290,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 19) 144) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+144#64) 8 = true at lo
  change s.mem.canWrite (s.regs.read 19#5+144#64+8#64) 8 = true at hi
  evaluateScalar commitOp2
  all_goals try rfl

def commitOp3 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem commitOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1164) (lo : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 291 s] s (commitOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨291,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨291,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19#5+72#64) 8 = true at lo
  evaluateScalar commitOp3
  all_goals try rfl

def commitOp4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 65536),pc := s.pc+4}

theorem commitOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1168) :
    Path engine os.profile a.b [observe a.b.entry 292 s] s (commitOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨292,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨292,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 65536 from rfl]
  evaluateScalar commitOp4
  all_goals try rfl

def commitOp5 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem commitOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1172) (lo : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 293 s] s (commitOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨293,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨293,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+72#64) 8 = true at lo
  evaluateScalar commitOp5
  all_goals try rfl

def commitOp6 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2056)),pc := s.pc+4}

theorem commitOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1176) (lo : s.mem.canRead (reg s 19+2056) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 294 s] s (commitOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨294,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨294,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2056) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2056#64) 8 = true at lo
  evaluateScalar commitOp6
  all_goals try rfl

def commitOp7 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+2112)),pc := s.pc+4}

theorem commitOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1180) (lo : s.mem.canRead (reg s 19+2112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 295 s] s (commitOp7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨295,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨295,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2112) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2112#64) 8 = true at lo
  evaluateScalar commitOp7
  all_goals try rfl

def commitOp8 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~reg s 10) true).2,pc := s.pc+4}

theorem commitOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1184) :
    Path engine os.profile a.b [observe a.b.entry 296 s] s (commitOp8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨296,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨296,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar commitOp8
  all_goals try rfl

def commitOp9 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .HI s.pstate then reg s 9 else reg s 10),pc := s.pc+4}

theorem commitOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1188) :
    Path engine os.profile a.b [observe a.b.entry 297 s] s (commitOp9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨297,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨297,by decide⟩ = .condSelect .W64 .CSEL (.gpr 9) (.gpr 9) (.gpr 10) .HI from rfl]
  evaluateScalar commitOp9
  all_goals try rfl

def commitOp10 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2112) (reg s 9),pc := s.pc+4}

theorem commitOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1192) (lo : s.mem.canWrite (reg s 19+2112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 298 s] s (commitOp10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨298,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨298,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 2112) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+2112#64) 8 = true at lo
  evaluateScalar commitOp10
  all_goals try rfl

def commitOp11 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem commitOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1196) :
    Path engine os.profile a.b [observe a.b.entry 299 s] s (commitOp11 s) := by
  apply wrapperAt e.geometry (size os _) ⟨299,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨299,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar commitOp11
  all_goals try rfl

def commitOp12 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem commitOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1200) :
    Path engine os.profile a.b [observe a.b.entry 300 s] s (commitOp12 s) := by
  apply wrapperAt e.geometry (size os _) ⟨300,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨300,by decide⟩ = .b 8 from rfl]
  evaluateScalar commitOp12
  all_goals try rfl

end Quic.TPRead.ARM64

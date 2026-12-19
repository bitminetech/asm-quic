import Proofs.QuicTPReadARM64TokenBranch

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

def requiredOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem requiredOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1080) (lo : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 270 s] s (requiredOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨270,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨270,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16) from rfl]
  change s.mem.canRead (s.regs.read 19#5+16#64) 8 = true at lo
  evaluateScalar requiredOp0
  all_goals try rfl

def requiredOp1 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+24}

theorem requiredOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1084) :
    Path engine os.profile a.b [observe a.b.entry 271 s] s (requiredOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨271,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨271,by decide⟩ = .cbz .W64 true (.gpr 9) 24 from rfl]
  evaluateScalar requiredOp1
  all_goals try rfl

def requiredOp2 (s : Arm64.State) : Arm64.State :=
  if ((reg s 23).setWidth 32).getLsbD 0 then {s with pc := s.pc+4} else {s with pc := s.pc+116}

theorem requiredOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1088) :
    Path engine os.profile a.b [observe a.b.entry 272 s] s (requiredOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨272,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨272,by decide⟩ = .tbz .W32 false (.gpr 23) 0 116 from rfl]
  evaluateScalar requiredOp2
  all_goals split <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  all_goals try rfl

def requiredOp3 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem requiredOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1092) (lo : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 273 s] s (requiredOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨273,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨273,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19#5+72#64) 8 = true at lo
  evaluateScalar requiredOp3
  all_goals try rfl

def requiredOp4 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2048).msb,z := (reg s 9 &&& 2048) == 0,c := false,v := false}, pc := s.pc+4}

theorem requiredOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1096) :
    Path engine os.profile a.b [observe a.b.entry 274 s] s (requiredOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨274,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨274,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2048 from rfl]
  evaluateScalar requiredOp4
  all_goals try rfl

def requiredOp5 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem requiredOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1100) :
    Path engine os.profile a.b [observe a.b.entry 275 s] s (requiredOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨275,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨275,by decide⟩ = .bCond .EQ 8 from rfl]
  evaluateScalar requiredOp5
  all_goals try rfl

def requiredOp6 (s : Arm64.State) : Arm64.State :=
  if ((reg s 23).setWidth 32).getLsbD 16 then {s with pc := s.pc+4} else {s with pc := s.pc+100}

theorem requiredOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1104) :
    Path engine os.profile a.b [observe a.b.entry 276 s] s (requiredOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨276,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨276,by decide⟩ = .tbz .W32 false (.gpr 23) 16 100 from rfl]
  evaluateScalar requiredOp6
  all_goals split <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  all_goals try rfl

end Quic.TPRead.ARM64

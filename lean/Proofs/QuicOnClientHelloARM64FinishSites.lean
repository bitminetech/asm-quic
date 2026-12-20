import Proofs.QuicOnClientHelloARM64ReaderRuns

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

def inst1952 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+72}

theorem at_inst1952 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1952) :
    Path engine os.profile a.b [observe a.b.entry 488 s] s (inst1952 s) := by
  apply wrapperAt e.geometry (size os _) ⟨488,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨488,by decide⟩ = .cbz .W64 true (.gpr 0) 72 from rfl]
  evaluateScalar inst1952
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1956 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+8) (reg s 26),pc := s.pc+4}

theorem at_inst1956 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1956)
    (access : s.mem.canWrite (reg s 20+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 489 s] s (inst1956 s) := by
  apply wrapperAt e.geometry (size os _) ⟨489,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨489,by decide⟩ = .str .X64 (.gpr 26) (.Offset (.gpr 20) 8) from rfl]
  simp [reg,Arm64.State.readReg64] at access
  evaluateScalar inst1956
  all_goals try rfl

def inst1960 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+632) (reg s 24),pc := s.pc+4}

theorem at_inst1960 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1960)
    (access : s.mem.canWrite (reg s 20+632) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 490 s] s (inst1960 s) := by
  apply wrapperAt e.geometry (size os _) ⟨490,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨490,by decide⟩ = .str .X64 (.gpr 24) (.Offset (.gpr 20) 632) from rfl]
  simp [reg,Arm64.State.readReg64] at access
  evaluateScalar inst1960
  all_goals try rfl

def inst1964 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+640) (reg s 25),pc := s.pc+4}

theorem at_inst1964 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1964)
    (access : s.mem.canWrite (reg s 20+640) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 491 s] s (inst1964 s) := by
  apply wrapperAt e.geometry (size os _) ⟨491,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨491,by decide⟩ = .str .X64 (.gpr 25) (.Offset (.gpr 20) 640) from rfl]
  simp [reg,Arm64.State.readReg64] at access
  evaluateScalar inst1964
  all_goals try rfl

def inst1968 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+56}

theorem at_inst1968 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1968) :
    Path engine os.profile a.b [observe a.b.entry 492 s] s (inst1968 s) := by
  apply wrapperAt e.geometry (size os _) ⟨492,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨492,by decide⟩ = .b 56 from rfl]
  evaluateScalar inst1968
  all_goals try rfl

end Quic.OnClientHello.ARM64

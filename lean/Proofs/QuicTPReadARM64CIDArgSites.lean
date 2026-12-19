import Proofs.QuicTPReadARM64CIDInvoke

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

theorem argOpDecode0 (k : Identity) :
    instruction ⟨cidByteIndex k + 5 + 0,by cases k <;> decide⟩ = .logicalShift .W32 .ORR (.gpr 10) .xzr .xzr .LSL 0 := by
  cases k <;> rfl

def argOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 0,pc := s.pc+4}

theorem argOpStep0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 0)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 5 + 0) s] s (argOp0 s) := by
  have pos : passSite k + 0 = 4 * (cidByteIndex k + 5 + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨cidByteIndex k + 5 + 0,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [argOpDecode0 k]
  evaluateScalar argOp0
  all_goals first | rfl | rw [BitVec.add_comm]

theorem argOpDecode1 (k : Identity) :
    instruction ⟨cidByteIndex k + 5 + 1,by cases k <;> decide⟩ = .str .X64 (.gpr 25) (.Offset .sp 144) := by
  cases k <;> rfl

def argOp1 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+144) (reg s 25),pc := s.pc+4}

theorem argOpStep1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 4)) (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 5 + 1) s] s (argOp1 s) := by
  have pos : passSite k + 4 = 4 * (cidByteIndex k + 5 + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨cidByteIndex k + 5 + 1,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [argOpDecode1 k]
  simp at access
  evaluateScalar argOp1
  all_goals first | rfl | rw [BitVec.add_comm]

theorem argOpDecode2 (k : Identity) :
    instruction ⟨cidByteIndex k + 5 + 2,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 144 false := by
  cases k <;> rfl

def argOp2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+144),pc := s.pc+4}

theorem argOpStep2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 5 + 2) s] s (argOp2 s) := by
  have pos : passSite k + 8 = 4 * (cidByteIndex k + 5 + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨cidByteIndex k + 5 + 2,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [argOpDecode2 k]
  evaluateScalar argOp2
  all_goals first | rfl | rw [BitVec.add_comm]

theorem argOpDecode3 (k : Identity) :
    instruction ⟨cidByteIndex k + 5 + 3,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 19) (BitVec.ofNat 12 k.offset) false := by
  cases k <;> rfl

def argOp3 (k : Identity) (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 19+BitVec.ofNat 64 k.offset),pc := s.pc+4}

theorem argOpStep3 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 5 + 3) s] s (argOp3 k s) := by
  have pos : passSite k + 12 = 4 * (cidByteIndex k + 5 + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨cidByteIndex k + 5 + 3,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [argOpDecode3 k]
  evaluateScalar argOp3
  rw [show BitVec.setWidth 64 (BitVec.ofNat 12 k.offset) = BitVec.ofNat 64 k.offset by
    cases k <;> decide]
  all_goals try rw [BitVec.add_comm]

theorem argOpDecode4 (k : Identity) :
    instruction ⟨cidByteIndex k + 5 + 4,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 152 false := by
  cases k <;> rfl

def argOp4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+152),pc := s.pc+4}

theorem argOpStep4 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 16)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 5 + 4) s] s (argOp4 s) := by
  have pos : passSite k + 16 = 4 * (cidByteIndex k + 5 + 4) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨cidByteIndex k + 5 + 4,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [argOpDecode4 k]
  evaluateScalar argOp4
  all_goals first | rfl | rw [BitVec.add_comm]

end Quic.TPRead.ARM64

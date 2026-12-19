import Proofs.QuicTPReadARM64Tag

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

theorem recoverDecode0 (k : ReadKind) :
    instruction ⟨readIndex k + 19,by cases k <;> decide⟩ = .cbz .W64 true (.gpr 0) 20 := by
  cases k <;> rfl

def recover0 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+4}

theorem recoverPath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 76)) (status : reg s 0 = 0) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 19) s] s (recover0 s) := by
  have bound : readIndex k + 19 < words.length := by cases k <;> decide
  have pos : readOffset k + 76 = 4 * (readIndex k + 19) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [recoverDecode0 k]
  change s.regs.read 0#5 = 0#64 at status
  evaluateScalar recover0
  all_goals try rfl

theorem recoverDecode1 (k : ReadKind) :
    instruction ⟨readIndex k + 20,by cases k <;> decide⟩ = .ldp .W64 false (.gpr 2) (.gpr 1) (.Offset .sp 112) := by
  cases k <;> rfl

def recover1 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 2 (s.mem.read64 (s.sp+112))).write 1 (s.mem.read64 (s.sp+112+8)),pc := s.pc+4}

theorem recoverPath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 80))
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+112) 8 = true)
    (hi : s.mem.canRead (s.sp+112+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 20) s] s (recover1 s) := by
  have bound : readIndex k + 20 < words.length := by cases k <;> decide
  have pos : readOffset k + 80 = 4 * (readIndex k + 20) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [recoverDecode1 k]
  try simp at lo
  try simp at hi
  evaluateScalar recover1
  all_goals try rfl

theorem recoverDecode2 (k : ReadKind) :
    instruction ⟨readIndex k + 21,by cases k <;> decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 128) := by
  cases k <;> rfl

def recover2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+128)),pc := s.pc+4}

theorem recoverPath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 84))
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+128) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 21) s] s (recover2 s) := by
  have bound : readIndex k + 21 < words.length := by cases k <;> decide
  have pos : readOffset k + 84 = 4 * (readIndex k + 21) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [recoverDecode2 k]
  try simp at lo
  evaluateScalar recover2
  all_goals try rfl

theorem recoverDecode3 (k : ReadKind) :
    instruction ⟨readIndex k + 22,by cases k <;> decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 2) .LSL 0 := by
  cases k <;> rfl

def recover3 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0 + reg s 2),pc := s.pc+4}

theorem recoverPath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 88)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 22) s] s (recover3 s) := by
  have bound : readIndex k + 22 < words.length := by cases k <;> decide
  have pos : readOffset k + 88 = 4 * (readIndex k + 22) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [recoverDecode3 k]
  evaluateScalar recover3
  rw [BitVec.add_comm]

theorem recoverDecode4 (k : ReadKind) :
    instruction ⟨readIndex k + 23,by cases k <;> decide⟩ = .b 12 := by
  cases k <;> rfl

def recover4 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+12}

theorem recoverPath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 92)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 23) s] s (recover4 s) := by
  have bound : readIndex k + 23 < words.length := by cases k <;> decide
  have pos : readOffset k + 92 = 4 * (readIndex k + 23) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [recoverDecode4 k]
  evaluateScalar recover4
  all_goals try rfl

end Quic.TPRead.ARM64

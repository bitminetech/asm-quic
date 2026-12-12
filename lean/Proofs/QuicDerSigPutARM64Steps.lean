import Proofs.QuicDerSigPutARM64Execution

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address event readAt writeAt)

private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 64) 8 = true ∧
      s.mem.canWrite (s.sp - 64 + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧
      s.mem.canWrite (s.sp + 16 + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true
  | 7 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
  | 9 | 18 => s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
  | 10 | 15 => s.spAligned = true ∧ s.mem.canRead (s.sp + 40) 8 = true
  | 16 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true
  | 20 => s.mem.canWrite (r s .x1) 1 = true
  | 21 => s.mem.canWrite (r s .x1 + 1) 1 = true
  | 23 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true
  | 24 => s.mem.canWrite (r s .x2) 8 = true
  | 26 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) off => write reg (s.mem.read64 (s.sp + off))
  let savePair := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 64)).setMem (savePair (s.sp - 64)
        (r s (.gpr 29)) (r s .lr))).advancePC
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem (savePair (s.sp + 16) (r s .x0) (r s .x1))).advancePC
  | 3 => (s.setMem (s.mem.write64 (s.sp + 32) (r s .x2))).advancePC
  | 4 | 11 => write .x1 (r s .x1 + 2)
  | 5 => write .x2 (s.sp + 40)
  | 6 => (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc - 152)
  | 7 => load .x0 16
  | 8 => write .x0 (r s .x0 + 32)
  | 9 | 18 => load .x1 24
  | 10 => load .x3 40
  | 12 => write .x1 (r s .x1 + r s .x3)
  | 13 => write .x2 (s.sp + 48)
  | 14 => (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc - 184)
  | 15 => load .x0 40
  | 16 => load .x3 48
  | 17 => write .x0 (r s .x0 + r s .x3)
  | 19 => write .x3 0x30
  | 20 => (s.setMem (s.mem.write8 (r s .x1) ((r s .x3).setWidth 8))).advancePC
  | 21 => (s.setMem (s.mem.write8 (r s .x1 + 1) ((r s .x0).setWidth 8))).advancePC
  | 22 => write .x0 (r s .x0 + 2)
  | 23 => load .x2 32
  | 24 => (s.setMem (s.mem.write64 (r s .x2) (r s .x0))).advancePC
  | 25 => write .x0 0
  | 26 => (((s.writeReg64 .sp (s.sp + 64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp))
        |>.writeReg64 .lr (s.mem.read64 (s.sp + 8))).advancePC
  | 27 => s.setPC (r s .lr)
  | _ => s

def instr (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

theorem evalScalar (base integer : Address) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : eval base integer false (instr i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 28 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instr, instructions, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [Grant, r, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals
    simp [eval, Program.evalInst, execInstWithSvc, execLdr, execMoveWide, execAddSubImm,
      execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, State.advancePC,
      State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg, State.readReg64,
      AddWithCarry64, r, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm, BitVec.add_assoc]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals rw [BitVec.add_comm]


theorem executesStep (base integer : Address) (s : State) (i : Fin words.length)
    (img : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = address base (4 * i.val)) (granted : Grant s i.val) :
    Executes base integer [observe (instr i) s] s (scalar s i.val) := by
  have decoded := fetchImage (integer := integer) img i pc
  change fetch base integer s = some (false, instr i) at decoded
  rw [← evalScalar base integer s i granted]
  exact .next live decoded (.stop _)

end Quic.DerSigPut.ARM64

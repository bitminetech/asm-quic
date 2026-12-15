import Proofs.QuicStreamDropARM64Fetch

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Quic.StreamDrop.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 48) 8 = true ∧
      s.mem.canWrite (s.sp - 48 + 8) 8 = true
  | 2 => s.mem.canRead (r s (g 1)) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧
      s.mem.canWrite (s.sp + 16 + 8) 8 = true
  | 5 => s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
  | 6 => s.mem.canRead (r s (g 9) + 72) 8 = true
  | 8 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
  | 10 => s.mem.canRead (r s (g 11)) 8 = true
  | 11 => s.mem.canWrite (r s (g 9) + 72) 8 = true
  | 12 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true
  | 16 => s.mem.canWrite (r s (g 9) + 80) 8 = true
  | 17 => s.mem.canWrite (r s (g 9) + 128) 8 = true
  | 18 => s.mem.canRead (r s (g 9) + 48) 8 = true
  | 21 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
  | 23 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true
  | 27 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 48)).setMem (save (s.sp - 48)
        (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => load (g 9) (r s (g 1))
  | 3 => write (g 9) (r s (g 0) + r s (g 9))
  | 4 => (s.setMem (save (s.sp + 16) (r s (g 0)) (r s (g 9)))).advancePC
  | 5 => load (g 9) (s.sp + 24)
  | 6 => load (g 10) (r s (g 9) + 72)
  | 7 => if r s (g 10) = 0 then s.setPC (s.pc + 36) else s.advancePC
  | 8 => load (g 0) (s.sp + 16)
  | 9 => write (g 11) (r s (g 0) + r s (g 10))
  | 10 => load (g 11) (r s (g 11))
  | 11 => (s.setMem (s.mem.write64 (r s (g 9) + 72) (r s (g 11)))).advancePC
  | 12 => (s.setMem (s.mem.write64 (s.sp + 32) (r s (g 10)))).advancePC
  | 13 => write (g 1) (s.sp + 32)
  | 14 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 0xffffffffffff4628)
  | 15 => s.setPC (s.pc - 40)
  | 16 => (s.setMem (s.mem.write64 (r s (g 9) + 80) 0)).advancePC
  | 17 => (s.setMem (s.mem.write64 (r s (g 9) + 128) 0)).advancePC
  | 18 => load (g 10) (r s (g 9) + 48)
  | 19 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 10) 256) s
  | 20 => (program 0).evalInst (.bCond .EQ 24) s
  | 21 => load (g 0) (s.sp + 16)
  | 22 => write (g 10) (r s (g 9) - r s (g 0))
  | 23 => (s.setMem (s.mem.write64 (s.sp + 32) (r s (g 10)))).advancePC
  | 24 => write (g 1) (s.sp + 32)
  | 25 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 44)
  | 26 => write (g 0) 0
  | 27 => (((s.writeReg64 .sp (s.sp + 48)).writeReg64 (g 29) (s.mem.read64 s.sp))
        |>.writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 28 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 29 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, StreamDrop.ARM64.offset, StreamDrop.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals congr 1 <;> bv_omega

theorem scalarStep {base callee : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base callee events (scalar s i.val) t) :
    Steps base callee (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.StreamDrop.ARM64

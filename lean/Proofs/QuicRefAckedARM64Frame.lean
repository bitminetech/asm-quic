import Proofs.QuicRefAckedARM64Memory

set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

namespace Quic.RefAcked.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 96) 8 = true ∧ s.mem.canWrite ((s.sp - 96) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 6 => s.mem.canRead (r s (g 1)) 8 = true
  | 8 | 17 => s.mem.canRead (r s (g 20)) 1 = true
  | 15 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true
  | 20 => s.mem.canRead (r s (g 20) + 8) 8 = true
  | 22 => s.mem.canRead (r s (g 20) + 14) 2 = true
  | 23 => s.mem.canRead (r s (g 20) + 1) 1 = true
  | 25 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 72) 8 = true ∧ s.mem.canWrite ((s.sp + 72) + 8) 8 = true
  | 26 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 88) 8 = true
  | 35 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 36 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 37 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 38 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 96)).setMem (save (s.sp - 96) (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => (s.setMem (save (s.sp + 16) (r s (g 19)) (r s (g 20)))).advancePC
  | 3 => (s.setMem (save (s.sp + 32) (r s (g 21)) (r s (g 22)))).advancePC
  | 4 => (s.setMem (save (s.sp + 48) (r s (g 23)) (r s (g 24)))).advancePC
  | 5 => write (g 19) (r s (g 0))
  | 6 => load (g 20) (r s (g 1))
  | 7 => write (g 20) (r s (g 19) + r s (g 20))
  | 8 => write (g 9) ((s.mem.read8 (r s (g 20))).setWidth 64)
  | 9 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 2 false) s
  | 10 => (program 0).evalInst (.bCond .EQ 12) s
  | 11 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 7 false) s
  | 12 => (program 0).evalInst (.bCond .NE 88) s
  | 13 => write (g 2) (s.sp + 64)
  | 14 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 520)
  | 15 => load (g 0) (s.sp + 64)
  | 16 => (program 0).evalInst (.cbz .W64 false (g 0) 72) s
  | 17 => write (g 9) ((s.mem.read8 (r s (g 20))).setWidth 64)
  | 18 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 7 false) s
  | 19 => (program 0).evalInst (.bCond .EQ 48) s
  | 20 => load (g 1) (r s (g 20) + 8)
  | 21 => write (g 1) (r s (g 1) &&& 0xffffffffffff)
  | 22 => write (g 2) ((s.mem.read16 (r s (g 20) + 14)).setWidth 64)
  | 23 => write (g 3) ((s.mem.read8 (r s (g 20) + 1)).setWidth 64)
  | 24 => write (g 3) (r s (g 3) &&& 1)
  | 25 => (s.setMem (save (s.sp + 72) (r s (g 1)) (r s (g 2)))).advancePC
  | 26 => (s.setMem (s.mem.write64 (s.sp + 88) (r s (g 3)))).advancePC
  | 27 => write (g 0) (r s (g 19))
  | 28 => write (g 1) (s.sp + 64)
  | 29 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 5564)
  | 30 => s.setPC (s.pc + 16)
  | 31 => write (g 0) (r s (g 19) + r s (g 0))
  | 32 => write (g 0) (r s (g 0) + 48)
  | 33 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 6188)
  | 34 => write (g 0) 0
  | 35 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 36 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 37 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 38 => (((s.writeReg64 .sp (s.sp + 96)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 39 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 40 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, RefAcked.ARM64.offset, RefAcked.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)
  simp only [State.readReg32,State.readReg64,State.readReg]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = 0
  · subst i
    simp
  · simp [BitVec.getLsbD_one,h, Ne.symm h]

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.RefAcked.ARM64

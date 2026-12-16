import Proofs.QuicRefLostARM64Memory

set_option maxHeartbeats 44000000
set_option linter.unusedSimpArgs false

namespace Quic.RefLost.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 96) 8 = true ∧ s.mem.canWrite ((s.sp - 96) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 6 => s.mem.canRead (r s (g 1)) 8 = true ∧ s.mem.canRead ((r s (g 1)) + 8) 8 = true
  | 9 => s.mem.canRead (r s (g 20)) 1 = true
  | 18 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true
  | 20 => s.mem.canRead (r s (g 0)) 8 = true
  | 23 => s.mem.canRead (r s (g 20) + 8) 8 = true
  | 25 => s.mem.canRead (r s (g 0) + 384) 8 = true
  | 28 => s.mem.canWrite (r s (g 0) + 384) 8 = true
  | 41 => s.mem.canRead (r s (g 20) + 4) 4 = true
  | 42 => s.mem.canWrite (r s (g 21) + 224) 8 = true
  | 55 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true
  | 59 => s.mem.canRead (r s (g 20) + 8) 8 = true
  | 61 => s.mem.canRead (r s (g 20) + 14) 2 = true
  | 63 => s.mem.canRead (r s (g 20) + 1) 1 = true
  | 66 => s.mem.canWrite (r s (g 1)) 8 = true ∧ s.mem.canWrite ((r s (g 1)) + 8) 8 = true
  | 67 => s.mem.canWrite (r s (g 1) + 16) 8 = true
  | 70 => s.mem.canRead (r s (g 0) + 48) 8 = true
  | 72 => s.mem.canWrite (r s (g 0) + 48) 8 = true
  | 74 => s.mem.canRead (r s (g 21) + 72) 8 = true
  | 76 => s.mem.canWrite (r s (g 21) + 72) 8 = true
  | 78 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 79 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 80 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 81 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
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
  | 6 => ((s.writeReg64 (g 20) (s.mem.read64 (r s (g 1)))).writeReg64 (g 21) (s.mem.read64 ((r s (g 1)) + 8))).advancePC
  | 7 => write (g 20) (r s (g 19) + r s (g 20))
  | 8 => write (g 21) (r s (g 19) + r s (g 21))
  | 9 => write (g 9) ((s.mem.read8 (r s (g 20))).setWidth 64)
  | 10 => write (g 22) 0x0
  | 11 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 2 false) s
  | 12 => (program 0).evalInst (.bCond .EQ 164) s
  | 13 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 1 false) s
  | 14 => (program 0).evalInst (.bCond .NE 64) s
  | 15 => write (g 0) (r s (g 1) + 0x10)
  | 16 => write (g 1) (s.sp + 0x40)
  | 17 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-3332#64))
  | 18 => load (g 0) (s.sp + 64)
  | 19 => write (g 0) (r s (g 21) + r s (g 0))
  | 20 => load (g 9) (r s (g 0))
  | 21 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 4) s
  | 22 => (program 0).evalInst (.bCond .NE 220) s
  | 23 => load (g 9) (r s (g 20) + 8)
  | 24 => write (g 9) (r s (g 9) &&& 0xffffffffffff)
  | 25 => load (g 10) (r s (g 0) + 384)
  | 26 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 9) (g 10) .LSL 0) s
  | 27 => (program 0).evalInst (.condSelect .W64 .CSEL (g 10) (g 9) (g 10) .CC) s
  | 28 => (s.setMem (s.mem.write64 (r s (g 0) + 384) (r s (g 10)))).advancePC
  | 29 => s.setPC (s.pc + 192)
  | 30 => write (g 10) 0x80
  | 31 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 3 false) s
  | 32 => (program 0).evalInst (.bCond .EQ 168) s
  | 33 => write (g 10) 0x100
  | 34 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 5 false) s
  | 35 => (program 0).evalInst (.bCond .EQ 156) s
  | 36 => write (g 10) 0x40
  | 37 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 6 false) s
  | 38 => (program 0).evalInst (.bCond .EQ 144) s
  | 39 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 9 false) s
  | 40 => (program 0).evalInst (.bCond .NE 16) s
  | 41 => write (g 10) ((s.mem.read32 (r s (g 20) + 4)).setWidth 64)
  | 42 => (s.setMem (s.mem.write64 (r s (g 21) + 224) (r s (g 10)))).advancePC
  | 43 => s.setPC (s.pc + 136)
  | 44 => write (g 22) 0x1000
  | 45 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 4 false) s
  | 46 => (program 0).evalInst (.bCond .EQ 28) s
  | 47 => write (g 22) 0x200
  | 48 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 7 false) s
  | 49 => (program 0).evalInst (.bCond .EQ 16) s
  | 50 => write (g 22) 0x400
  | 51 => (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (g 9) 8 false) s
  | 52 => (program 0).evalInst (.bCond .NE 100) s
  | 53 => write (g 2) (s.sp + 0x40)
  | 54 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 168)
  | 55 => load (g 0) (s.sp + 64)
  | 56 => (program 0).evalInst (.cbz .W64 false (g 0) 84) s
  | 57 => write (g 0) (r s (g 19) + r s (g 0))
  | 58 => (program 0).evalInst (.cbz .W64 true (g 22) 48) s
  | 59 => load (g 9) (r s (g 20) + 8)
  | 60 => write (g 9) (r s (g 9) &&& 0xffffffffffff)
  | 61 => write (g 10) ((s.mem.read16 (r s (g 20) + 14)).setWidth 64)
  | 62 => write (g 10) (r s (g 9) + r s (g 10))
  | 63 => write (g 11) ((s.mem.read8 (r s (g 20) + 1)).setWidth 64)
  | 64 => write (g 11) (r s (g 11) &&& 0x1)
  | 65 => write (g 1) (s.sp + 0x40)
  | 66 => (s.setMem (save (r s (g 1)) (r s (g 9)) (r s (g 10)))).advancePC
  | 67 => (s.setMem (s.mem.write64 (r s (g 1) + 16) (r s (g 11)))).advancePC
  | 68 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 5712)
  | 69 => s.setPC (s.pc + 32)
  | 70 => load (g 9) (r s (g 0) + 48)
  | 71 => write (g 9) (r s (g 9) ||| r s (g 22))
  | 72 => (s.setMem (s.mem.write64 (r s (g 0) + 48) (r s (g 9)))).advancePC
  | 73 => s.setPC (s.pc + 16)
  | 74 => load (g 9) (r s (g 21) + 72)
  | 75 => write (g 9) (r s (g 9) ||| r s (g 10))
  | 76 => (s.setMem (s.mem.write64 (r s (g 21) + 72) (r s (g 9)))).advancePC
  | 77 => write (g 0) 0
  | 78 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 79 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 80 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 81 => (((s.writeReg64 .sp (s.sp + 96)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 82 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 83 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, RefLost.ARM64.offset, RefLost.ARM64.x]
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

end Quic.RefLost.ARM64

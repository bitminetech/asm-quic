import Proofs.QuicRecordGoneARM64Memory

set_option maxHeartbeats 44000000
set_option linter.unusedSimpArgs false

namespace Quic.RecordGone.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 128) 8 = true ∧ s.mem.canWrite ((s.sp - 128) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 5 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 64) 8 = true ∧ s.mem.canWrite ((s.sp + 64) + 8) 8 = true
  | 6 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 80) 8 = true ∧ s.mem.canWrite ((s.sp + 80) + 8) 8 = true
  | 8 => s.mem.canRead (r s (g 1)) 8 = true ∧ s.mem.canRead ((r s (g 1)) + 8) 8 = true
  | 9 => s.mem.canRead ((r s (g 1)) + 16) 8 = true
  | 12 => s.mem.canRead ((r s (g 20)) + 16) 8 = true
  | 14 => s.mem.canWrite ((r s (g 20)) + 16) 8 = true
  | 18 => s.mem.canRead ((r s (g 19)) + 2224) 8 = true
  | 21 => s.mem.canWrite ((r s (g 19)) + 2224) 8 = true
  | 25 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 29 => s.spAligned = true ∧ s.mem.canRead (s.sp + 104) 8 = true
  | 31 => s.mem.canRead ((r s (g 0)) + 488) 8 = true
  | 34 => s.mem.canWrite ((r s (g 0)) + 488) 8 = true
  | 39 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 47 => s.mem.canWrite ((r s (g 1)) + 8) 8 = true ∧ s.mem.canWrite (((r s (g 1)) + 8) + 8) 8 = true
  | 53 => s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧ s.mem.canRead ((s.sp + 80) + 8) 8 = true
  | 54 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧ s.mem.canRead ((s.sp + 64) + 8) 8 = true
  | 55 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 56 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 57 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 58 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 128)).setMem (save (s.sp - 128) (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => (s.setMem (save (s.sp + 16) (r s (g 19)) (r s (g 20)))).advancePC
  | 3 => (s.setMem (save (s.sp + 32) (r s (g 21)) (r s (g 22)))).advancePC
  | 4 => (s.setMem (save (s.sp + 48) (r s (g 23)) (r s (g 24)))).advancePC
  | 5 => (s.setMem (save (s.sp + 64) (r s (g 25)) (r s (g 26)))).advancePC
  | 6 => (s.setMem (save (s.sp + 80) (r s (g 27)) (r s (g 28)))).advancePC
  | 7 => write (g 27) (r s (g 0))
  | 8 => ((s.writeReg64 (g 19) (s.mem.read64 (r s (g 1)))).writeReg64 (g 20) (s.mem.read64 ((r s (g 1)) + 8))).advancePC
  | 9 => load (g 21) ((r s (g 1)) + 16)
  | 10 => write (g 19) ((r s (g 27)) + (r s (g 19)))
  | 11 => write (g 20) ((r s (g 27)) + (r s (g 20)))
  | 12 => load (g 22) ((r s (g 20)) + 16)
  | 13 => write (g 9) ((r s (g 22)) &&& 0xfffffffffeffffff)
  | 14 => (s.setMem (s.mem.write64 ((r s (g 20)) + 16) (r s (g 9)))).advancePC
  | 15 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 22) 0x4000000) s
  | 16 => (program 0).evalInst (.bCond .EQ 24) s
  | 17 => write (g 9) ((r s (g 22)) &&& 0xffff)
  | 18 => load (g 10) ((r s (g 19)) + 2224)
  | 19 => (program 0).evalInst (.addSubShift .W64 .SUBS (g 10) (g 10) (g 9) .LSL 0) s
  | 20 => (program 0).evalInst (.condSelect .W64 .CSEL (g 10) .xzr (g 10) .CC) s
  | 21 => (s.setMem (s.mem.write64 ((r s (g 19)) + 2224) (r s (g 10)))).advancePC
  | 22 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 22) 0x2000000) s
  | 23 => (program 0).evalInst (.bCond .EQ 48) s
  | 24 => (program 0).evalInst (.bitfield .W64 .UBFM (g 1) (g 22) 16 23) s
  | 25 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 1)))).advancePC
  | 26 => write (g 0) (s.sp + 0x60)
  | 27 => write (g 1) (s.sp + 0x68)
  | 28 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-2608#64))
  | 29 => load (g 0) (s.sp + 104)
  | 30 => write (g 0) ((r s (g 19)) + (r s (g 0)))
  | 31 => load (g 9) ((r s (g 0)) + 488)
  | 32 => (program 0).evalInst (.addSubImm .W64 .SUBS (g 9) (g 9) 1 false) s
  | 33 => (program 0).evalInst (.condSelect .W64 .CSEL (g 9) .xzr (g 9) .CC) s
  | 34 => (s.setMem (s.mem.write64 ((r s (g 0)) + 488) (r s (g 9)))).advancePC
  | 35 => (program 0).evalInst (.bitfield .W64 .UBFM (g 24) (g 22) 32 39) s
  | 36 => write (g 25) ((r s (g 20)) + 0x18)
  | 37 => (program 0).evalInst (.cbz .W64 false (g 24) 60) s
  | 38 => write (g 9) ((r s (g 25)) - (r s (g 27)))
  | 39 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 9)))).advancePC
  | 40 => write (g 0) (r s (g 27))
  | 41 => write (g 1) (s.sp + 0x60)
  | 42 => (program 0).evalInst (.cbz .W64 false (g 21) 12) s
  | 43 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 404)
  | 44 => s.setPC (s.pc + 20)
  | 45 => write (g 9) ((r s (g 19)) - (r s (g 27)))
  | 46 => (program 0).evalInst (.bitfield .W64 .UBFM (g 10) (g 22) 16 23) s
  | 47 => (s.setMem (save ((r s (g 1)) + 8) (r s (g 9)) (r s (g 10)))).advancePC
  | 48 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 576)
  | 49 => write (g 25) ((r s (g 25)) + 0x10)
  | 50 => write (g 24) ((r s (g 24)) - 0x1)
  | 51 => s.setPC (s.pc + (-56#64))
  | 52 => write (g 0) 0x0
  | 53 => ((s.writeReg64 (g 27) (s.mem.read64 (s.sp + 80))).writeReg64 (g 28) (s.mem.read64 ((s.sp + 80) + 8))).advancePC
  | 54 => ((s.writeReg64 (g 25) (s.mem.read64 (s.sp + 64))).writeReg64 (g 26) (s.mem.read64 ((s.sp + 64) + 8))).advancePC
  | 55 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 56 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 57 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 58 => (((s.writeReg64 .sp (s.sp + 128)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 59 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 60 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, RecordGone.ARM64.offset, RecordGone.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.RecordGone.ARM64

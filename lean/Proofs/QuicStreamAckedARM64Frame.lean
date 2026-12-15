import Proofs.QuicStreamAckedARM64Memory

set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

namespace Quic.StreamAcked.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 96) 8 = true ∧ s.mem.canWrite ((s.sp - 96) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 6 => s.mem.canRead (r s (g 1)) 8 = true ∧ s.mem.canRead ((r s (g 1)) + 8) 8 = true
  | 7 => s.mem.canRead ((r s (g 1)) + 16) 8 = true ∧ s.mem.canRead (((r s (g 1)) + 16) + 8) 8 = true
  | 10 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 88) 8 = true
  | 11 => s.mem.canRead ((r s (g 20)) + 48) 8 = true
  | 16 => s.mem.canWrite ((r s (g 20)) + 48) 8 = true
  | 17 => s.mem.canRead ((r s (g 20)) + 200) 8 = true
  | 19 => s.mem.canWrite ((r s (g 20)) + 200) 8 = true
  | 21 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 64) 8 = true ∧ s.mem.canWrite ((s.sp + 64) + 8) 8 = true
  | 23 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 80) 8 = true
  | 28 => s.mem.canRead ((r s (g 20)) + 112) 8 = true
  | 33 => s.mem.canWrite ((r s (g 20)) + 112) 8 = true
  | 35 => s.mem.canRead ((r s (g 20)) + 288) 8 = true ∧ s.mem.canRead (((r s (g 20)) + 288) + 8) 8 = true
  | 41 => s.mem.canWrite ((r s (g 20)) + 200) 1 = true
  | 50 => s.mem.canWrite (r s (g 1)) 8 = true ∧ s.mem.canWrite ((r s (g 1)) + 8) 8 = true
  | 51 => s.mem.canWrite ((r s (g 1)) + 16) 8 = true
  | 58 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 59 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 60 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 61 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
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
  | 6 => ((s.writeReg64 (g 9) (s.mem.read64 (r s (g 1)))).writeReg64 (g 21) (s.mem.read64 ((r s (g 1)) + 8))).advancePC
  | 7 => ((s.writeReg64 (g 22) (s.mem.read64 ((r s (g 1)) + 16))).writeReg64 (g 3) (s.mem.read64 (((r s (g 1)) + 16) + 8))).advancePC
  | 8 => write (g 20) ((r s (g 19)) + (r s (g 9)))
  | 9 => write (g 22) ((r s (g 21)) + (r s (g 22)))
  | 10 => (s.setMem (s.mem.write64 (s.sp + 88) (r s (g 9)))).advancePC
  | 11 => load (g 9) ((r s (g 20)) + 48)
  | 12 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 2048) s
  | 13 => (program 0).evalInst (.bCond .NE 176) s
  | 14 => (program 0).evalInst (.cbz .W64 false (g 3) 24) s
  | 15 => write (g 9) ((r s (g 9)) ||| 32)
  | 16 => (s.setMem (s.mem.write64 ((r s (g 20)) + 48) (r s (g 9)))).advancePC
  | 17 => load (g 10) ((r s (g 20)) + 200)
  | 18 => write (g 10) ((r s (g 10)) ||| 0x8000000000000000)
  | 19 => (s.setMem (s.mem.write64 ((r s (g 20)) + 200) (r s (g 10)))).advancePC
  | 20 => write (g 0) ((r s (g 20)) + 200)
  | 21 => (s.setMem (save (s.sp + 64) (r s (g 21)) (r s (g 22)))).advancePC
  | 22 => write (g 9) 6
  | 23 => (s.setMem (s.mem.write64 (s.sp + 80) (r s (g 9)))).advancePC
  | 24 => write (g 1) (s.sp + 64)
  | 25 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 572)
  | 26 => (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (g 0) 1 false) s
  | 27 => (program 0).evalInst (.bCond .NE 108) s
  | 28 => load (g 9) ((r s (g 20)) + 112)
  | 29 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 21) (g 9) .LSL 0) s
  | 30 => (program 0).evalInst (.bCond .HI 20) s
  | 31 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 22) (g 9) .LSL 0) s
  | 32 => (program 0).evalInst (.condSelect .W64 .CSEL (g 9) (g 22) (g 9) .HI) s
  | 33 => (s.setMem (s.mem.write64 ((r s (g 20)) + 112) (r s (g 9)))).advancePC
  | 34 => s.setPC (s.pc + 80)
  | 35 => ((s.writeReg64 (g 9) (s.mem.read64 ((r s (g 20)) + 288))).writeReg64 (g 10) (s.mem.read64 (((r s (g 20)) + 288) + 8))).advancePC
  | 36 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 21) (g 9) .LSL 0) s
  | 37 => (program 0).evalInst (.bCond .CS 32) s
  | 38 => write (g 21) (r s (g 9))
  | 39 => write (g 22) (r s (g 10))
  | 40 => write (g 9) 5
  | 41 => (s.setMem (s.mem.write8 ((r s (g 20)) + 200) ((r s (g 9)).setWidth 8))).advancePC
  | 42 => write (g 0) ((r s (g 20)) + 200)
  | 43 => write (g 1) (s.sp + 64)
  | 44 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 496)
  | 45 => write (g 0) (r s (g 19))
  | 46 => write (g 1) (s.sp + 88)
  | 47 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 68)
  | 48 => write (g 0) (r s (g 20))
  | 49 => write (g 1) (s.sp + 64)
  | 50 => (s.setMem (save (r s (g 1)) (r s (g 21)) (r s (g 22)))).advancePC
  | 51 => (s.setMem (s.mem.write64 ((r s (g 1)) + 16) 0)).advancePC
  | 52 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 288)
  | 53 => s.setPC (s.pc + 16)
  | 54 => write (g 0) (r s (g 19))
  | 55 => write (g 1) (s.sp + 88)
  | 56 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 32)
  | 57 => write (g 0) 0
  | 58 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 59 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 60 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 61 => (((s.writeReg64 .sp (s.sp + 96)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 62 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 63 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, StreamAcked.ARM64.offset, StreamAcked.ARM64.x]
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

end Quic.StreamAcked.ARM64

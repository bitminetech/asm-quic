import Proofs.QuicStreamAdvanceARM64Fetch

set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

namespace Quic.StreamAdvance.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 48) 8 = true ∧
      s.mem.canWrite (s.sp - 48 + 8) 8 = true
  | 2 => s.mem.canRead (r s (g 1)) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 5 => s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
  | 6 => s.mem.canRead (r s (g 9) + 200) 1 = true
  | 8 => s.mem.canRead (r s (g 9) + 208) 8 = true ∧ s.mem.canRead ((r s (g 9) + 208) + 8) 8 = true
  | 9 => s.mem.canRead (r s (g 9) + 112) 8 = true
  | 14 => s.mem.canWrite (r s (g 9) + 112) 8 = true
  | 17 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 21 => s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
  | 22 => s.mem.canRead (r s (g 9) + 72) 8 = true
  | 24 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
  | 26 => s.mem.canRead (r s (g 11) + 8) 8 = true
  | 27 => s.mem.canRead (r s (g 9) + 88) 8 = true
  | 29 => s.mem.canRead (r s (g 9) + 112) 8 = true
  | 32 => s.mem.canWrite (r s (g 9) + 88) 8 = true
  | 33 => s.mem.canRead (r s (g 11)) 8 = true
  | 34 => s.mem.canWrite (r s (g 9) + 72) 8 = true
  | 36 => s.mem.canWrite (r s (g 9) + 80) 8 = true
  | 37 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true
  | 41 => s.mem.canRead (r s (g 9) + 200) 8 = true
  | 43 => s.mem.canRead (r s (g 9) + 112) 8 = true
  | 44 => s.mem.canRead (r s (g 9) + 96) 8 = true
  | 47 => s.mem.canRead (r s (g 9) + 48) 8 = true
  | 49 => s.mem.canWrite (r s (g 9) + 48) 8 = true
  | 51 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 48)).setMem (save (s.sp - 48) (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => load (g 9) (r s (g 1))
  | 3 => write (g 9) (r s (g 0) + r s (g 9))
  | 4 => (s.setMem (save (s.sp + 16) (r s (g 0)) (r s (g 9)))).advancePC
  | 5 => load (g 9) (s.sp + 24)
  | 6 => write (g 10) ((s.mem.read8 (r s (g 9) + 200)).zeroExtend 64)
  | 7 => (program 0).evalInst (.cbz .W32 false (g 10) 56) s
  | 8 => ((s.writeReg64 (g 11) (s.mem.read64 (r s (g 9) + 208))).writeReg64 (g 12) (s.mem.read64 (r s (g 9) + 208 + 8))).advancePC
  | 9 => load (g 13) (r s (g 9) + 112)
  | 10 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 13) .LSL 0) s
  | 11 => (program 0).evalInst (.bCond .HI 40) s
  | 12 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 12) (g 13) .LSL 0) s
  | 13 => (program 0).evalInst (.condSelect .W64 .CSEL (g 13) (g 12) (g 13) .HI) s
  | 14 => (s.setMem (s.mem.write64 (r s (g 9) + 112) (r s (g 13)))).advancePC
  | 15 => write (g 0) (r s (g 9) + 200)
  | 16 => write (g 1) 6
  | 17 => (s.setMem (save (s.sp + 32) 0 (r s (g 1)))).advancePC
  | 18 => write (g 1) (s.sp + 32)
  | 19 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 708)
  | 20 => s.setPC (s.pc - 60)
  | 21 => load (g 9) (s.sp + 24)
  | 22 => load (g 10) (r s (g 9) + 72)
  | 23 => if r s (g 10) = 0 then s.setPC (s.pc + 72) else s.advancePC
  | 24 => load (g 0) (s.sp + 16)
  | 25 => write (g 11) (r s (g 0) + r s (g 10))
  | 26 => load (g 12) (r s (g 11) + 8)
  | 27 => load (g 13) (r s (g 9) + 88)
  | 28 => write (g 12) (r s (g 13) + r s (g 12))
  | 29 => load (g 13) (r s (g 9) + 112)
  | 30 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 12) (g 13) .LSL 0) s
  | 31 => (program 0).evalInst (.bCond .HI 40) s
  | 32 => (s.setMem (s.mem.write64 (r s (g 9) + 88) (r s (g 12)))).advancePC
  | 33 => load (g 11) (r s (g 11))
  | 34 => (s.setMem (s.mem.write64 (r s (g 9) + 72) (r s (g 11)))).advancePC
  | 35 => (program 0).evalInst (.cbz .W64 true (g 11) 8) s
  | 36 => (s.setMem (s.mem.write64 (r s (g 9) + 80) 0)).advancePC
  | 37 => (s.setMem (s.mem.write64 (s.sp + 32) (r s (g 10)))).advancePC
  | 38 => write (g 1) (s.sp + 32)
  | 39 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc - 48156)
  | 40 => s.setPC (s.pc - 76)
  | 41 => load (g 10) (r s (g 9) + 200)
  | 42 => (program 0).evalInst (.tbz .W64 false (g 10) 63 32) s
  | 43 => load (g 10) (r s (g 9) + 112)
  | 44 => load (g 11) (r s (g 9) + 96)
  | 45 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 10) (g 11) .LSL 0) s
  | 46 => (program 0).evalInst (.bCond .CC 16) s
  | 47 => load (g 10) (r s (g 9) + 48)
  | 48 => write (g 10) (r s (g 10) ||| 64)
  | 49 => (s.setMem (s.mem.write64 (r s (g 9) + 48) (r s (g 10)))).advancePC
  | 50 => write (g 0) 0
  | 51 => (((s.writeReg64 .sp (s.sp + 48)).writeReg64 (g 29) (s.mem.read64 s.sp)) |>.writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 52 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 53 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, StreamAdvance.ARM64.offset, StreamAdvance.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

theorem scalarStep {base callee : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base callee events (scalar s i.val) t) :
    Steps base callee (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.StreamAdvance.ARM64

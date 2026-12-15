import Proofs.QuicStreamResetLocalARM64Fetch

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Quic.StreamResetLocal.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 16) 8 = true ∧
      s.mem.canWrite (s.sp - 16 + 8) 8 = true
  | 2 => s.mem.canRead (r s (g 1)) 8 = true
  | 4 => s.mem.canRead (r s (g 2)) 8 = true
  | 5 => s.mem.canWrite (r s (g 3) + 64) 8 = true
  | 6 => s.mem.canRead (r s (g 3) + 48) 8 = true
  | 16 => s.mem.canWrite (r s (g 3) + 48) 8 = true
  | 19 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 16)).setMem (save (s.sp - 16)
        (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => load (g 3) (r s (g 1))
  | 3 => write (g 3) (r s (g 0) + r s (g 3))
  | 4 => load (g 4) (r s (g 2))
  | 5 => (s.setMem (s.mem.write64 (r s (g 3) + 64) (r s (g 4)))).advancePC
  | 6 => load (g 9) (r s (g 3) + 48)
  | 7 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 2048) s
  | 8 => (program 0).evalInst (.bCond .NE 40) s
  | 9 => write (g 10) 18944
  | 10 => (program 0).evalInst (.logicalShift .W64 .ORR (g 9) (g 9) (g 10) .LSL 0) s
  | 11 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 256) s
  | 12 => (program 0).evalInst (.bCond .NE 12) s
  | 13 => write (g 10) 1280
  | 14 => (program 0).evalInst (.logicalShift .W64 .ORR (g 9) (g 9) (g 10) .LSL 0) s
  | 15 => (program 0).evalInst (.logicalImm .W64 .AND (g 9) (g 9) (-13)) s
  | 16 => (s.setMem (s.mem.write64 (r s (g 3) + 48) (r s (g 9)))).advancePC
  | 17 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 44)
  | 18 => write (g 0) 0
  | 19 => (((s.writeReg64 .sp (s.sp + 16)).writeReg64 (g 29) (s.mem.read64 s.sp))
        |>.writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 20 => s.setPC (r s (g 30))
  | _ => s

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 21 at valid
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, StreamResetLocal.ARM64.offset, StreamResetLocal.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals congr 1 <;> bv_omega

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.StreamResetLocal.ARM64

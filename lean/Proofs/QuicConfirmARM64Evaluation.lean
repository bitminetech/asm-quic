import Proofs.QuicConfirmARM64Memory

set_option maxHeartbeats 66000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false

namespace Quic.Confirm.Machine.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 112) 8 = true ∧ s.mem.canWrite ((s.sp - 112) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 5 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 64) 8 = true ∧ s.mem.canWrite ((s.sp + 64) + 8) 8 = true
  | 6 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 80) 8 = true ∧ s.mem.canWrite ((s.sp + 80) + 8) 8 = true
  | 8 => s.mem.canRead (r s (g 1)) 8 = true
  | 10 => s.mem.canRead ((r s (g 19)) + 72) 8 = true
  | 12 => s.mem.canWrite ((r s (g 19)) + 72) 8 = true
  | 15 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true ∧ s.mem.canWrite ((s.sp + 96) + 8) 8 = true
  | 18 => s.mem.canRead ((r s (g 19)) + 2032) 8 = true
  | 19 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 23 => s.mem.canWrite ((r s (g 19)) + 2032) 8 = true
  | 25 => s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧ s.mem.canRead ((s.sp + 80) + 8) 8 = true
  | 26 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧ s.mem.canRead ((s.sp + 64) + 8) 8 = true
  | 27 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 28 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 29 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 30 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 112)).setMem (save (s.sp - 112) (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => (s.setMem (save (s.sp + 16) (r s (g 19)) (r s (g 20)))).advancePC
  | 3 => (s.setMem (save (s.sp + 32) (r s (g 21)) (r s (g 22)))).advancePC
  | 4 => (s.setMem (save (s.sp + 48) (r s (g 23)) (r s (g 24)))).advancePC
  | 5 => (s.setMem (save (s.sp + 64) (r s (g 25)) (r s (g 26)))).advancePC
  | 6 => (s.setMem (save (s.sp + 80) (r s (g 27)) (r s (g 28)))).advancePC
  | 7 => write (g 27) (r s (g 0))
  | 8 => load (g 19) (r s (g 1))
  | 9 => write (g 19) ((r s (g 27)) + (r s (g 19)))
  | 10 => load (g 9) ((r s (g 19)) + 72)
  | 11 => write (g 9) ((r s (g 9)) ||| 8)
  | 12 => (s.setMem (s.mem.write64 ((r s (g 19)) + 72) (r s (g 9)))).advancePC
  | 13 => write (g 9) ((r s (g 19)) - (r s (g 0)))
  | 14 => write (g 10) 1
  | 15 => (s.setMem (save (s.sp + 96) (r s (g 9)) (r s (g 10)))).advancePC
  | 16 => write (g 1) (s.sp + 96)
  | 17 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-292#64))
  | 18 => load (g 0) ((r s (g 19)) + 2032)
  | 19 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 0)))).advancePC
  | 20 => write (g 1) (s.sp + 96)
  | 21 => write (g 0) (r s (g 27))
  | 22 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-40216#64))
  | 23 => (s.setMem (s.mem.write64 ((r s (g 19)) + 2032) 0)).advancePC
  | 24 => write (g 0) 0
  | 25 => ((s.writeReg64 (g 27) (s.mem.read64 (s.sp + 80))).writeReg64 (g 28) (s.mem.read64 ((s.sp + 80) + 8))).advancePC
  | 26 => ((s.writeReg64 (g 25) (s.mem.read64 (s.sp + 64))).writeReg64 (g 26) (s.mem.read64 ((s.sp + 64) + 8))).advancePC
  | 27 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 28 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 29 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 30 => (((s.writeReg64 .sp (s.sp + 112)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 31 => s.setPC (r s (g 30))
  | _ => s

private theorem evalGroup0 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, Confirm.Machine.ARM64.offset, Confirm.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup1 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, Confirm.Machine.ARM64.offset, Confirm.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  have cover : ∀ j : Fin words.length,
      j.val ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ∨
      j.val ∈ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by decide +kernel
  rcases cover i with h | h
  · exact evalGroup0 base s i h granted
  · exact evalGroup1 base s i h granted

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.Confirm.Machine.ARM64

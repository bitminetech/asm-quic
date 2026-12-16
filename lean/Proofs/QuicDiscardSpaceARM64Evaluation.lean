import Proofs.QuicDiscardSpaceARM64Memory

set_option maxHeartbeats 66000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false

namespace Quic.DiscardSpace.Machine.ARM64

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
  | 14 => s.spAligned = true ∧ s.mem.canRead (s.sp + 96) 8 = true
  | 16 => s.mem.canRead (r s (g 21)) 8 = true
  | 20 => s.mem.canWrite (r s (g 21)) 8 = true
  | 24 => s.mem.canRead ((r s (g 21)) + 368) 8 = true
  | 25 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 29 => s.mem.canRead ((r s (g 21)) + 392) 8 = true
  | 30 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 34 => s.mem.canWrite ((r s (g 21)) + 368) 8 = true
  | 35 => s.mem.canWrite ((r s (g 21)) + 392) 8 = true
  | 36 => s.mem.canWrite ((r s (g 21)) + 376) 8 = true
  | 37 => s.mem.canWrite ((r s (g 21)) + 384) 8 = true
  | 38 => s.mem.canWrite ((r s (g 21)) + 40) 8 = true
  | 40 => s.mem.canWrite ((r s (g 21)) + 48) 8 = true
  | 41 => s.mem.canWrite ((r s (g 21)) + 56) 8 = true
  | 42 => s.mem.canWrite ((r s (g 21)) + 64) 8 = true
  | 43 => s.mem.canWrite ((r s (g 19)) + 2296) 8 = true
  | 47 => s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧ s.mem.canRead ((s.sp + 80) + 8) 8 = true
  | 48 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧ s.mem.canRead ((s.sp + 64) + 8) 8 = true
  | 49 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 50 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 51 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 52 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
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
  | 10 => write (g 20) (r s (g 1))
  | 11 => write (g 0) ((r s (g 20)) + 8)
  | 12 => write (g 1) (s.sp + 96)
  | 13 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-964#64))
  | 14 => load (g 21) (s.sp + 96)
  | 15 => write (g 21) ((r s (g 19)) + (r s (g 21)))
  | 16 => load (g 9) (r s (g 21))
  | 17 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 4) s
  | 18 => (program 0).evalInst (.bCond .NE 116) s
  | 19 => write (g 9) 4
  | 20 => (s.setMem (s.mem.write64 (r s (g 21)) (r s (g 9)))).advancePC
  | 21 => write (g 0) (r s (g 27))
  | 22 => write (g 1) (r s (g 20))
  | 23 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (1812#64))
  | 24 => load (g 0) ((r s (g 21)) + 368)
  | 25 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 0)))).advancePC
  | 26 => write (g 1) (s.sp + 96)
  | 27 => write (g 0) (r s (g 27))
  | 28 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-40016#64))
  | 29 => load (g 0) ((r s (g 21)) + 392)
  | 30 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 0)))).advancePC
  | 31 => write (g 1) (s.sp + 96)
  | 32 => write (g 0) (r s (g 27))
  | 33 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-40036#64))
  | 34 => (s.setMem (s.mem.write64 ((r s (g 21)) + 368) 0)).advancePC
  | 35 => (s.setMem (s.mem.write64 ((r s (g 21)) + 392) 0)).advancePC
  | 36 => (s.setMem (s.mem.write64 ((r s (g 21)) + 376) 0)).advancePC
  | 37 => (s.setMem (s.mem.write64 ((r s (g 21)) + 384) 0)).advancePC
  | 38 => (s.setMem (s.mem.write64 ((r s (g 21)) + 40) 0)).advancePC
  | 39 => write (g 9) (-1)
  | 40 => (s.setMem (s.mem.write64 ((r s (g 21)) + 48) (r s (g 9)))).advancePC
  | 41 => (s.setMem (s.mem.write64 ((r s (g 21)) + 56) (r s (g 9)))).advancePC
  | 42 => (s.setMem (s.mem.write64 ((r s (g 21)) + 64) (r s (g 9)))).advancePC
  | 43 => (s.setMem (s.mem.write64 ((r s (g 19)) + 2296) 0)).advancePC
  | 44 => write (g 0) (r s (g 19))
  | 45 => write (g 1) ((r s (g 27)) + 208)
  | 46 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (4568#64))
  | 47 => ((s.writeReg64 (g 27) (s.mem.read64 (s.sp + 80))).writeReg64 (g 28) (s.mem.read64 ((s.sp + 80) + 8))).advancePC
  | 48 => ((s.writeReg64 (g 25) (s.mem.read64 (s.sp + 64))).writeReg64 (g 26) (s.mem.read64 ((s.sp + 64) + 8))).advancePC
  | 49 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 50 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 51 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 52 => (((s.writeReg64 .sp (s.sp + 112)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 53 => s.setPC (r s (g 30))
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
    BitVec.add_assoc, DiscardSpace.Machine.ARM64.offset, DiscardSpace.Machine.ARM64.x]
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
    BitVec.add_assoc, DiscardSpace.Machine.ARM64.offset, DiscardSpace.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup2 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47])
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
    BitVec.add_assoc, DiscardSpace.Machine.ARM64.offset, DiscardSpace.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup3 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [48,49,50,51,52,53])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DiscardSpace.Machine.ARM64.offset, DiscardSpace.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  have cover : ∀ j : Fin words.length,
      j.val ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ∨
      j.val ∈ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] ∨
      j.val ∈ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] ∨
      j.val ∈ [48,49,50,51,52,53] := by decide +kernel
  rcases cover i with h | h | h | h
  · exact evalGroup0 base s i h granted
  · exact evalGroup1 base s i h granted
  · exact evalGroup2 base s i h granted
  · exact evalGroup3 base s i h granted

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.DiscardSpace.Machine.ARM64

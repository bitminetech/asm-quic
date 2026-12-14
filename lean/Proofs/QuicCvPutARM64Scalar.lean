import Proofs.QuicCvPutARM64Loop
import Proofs.QuicCvPutBaseline

namespace Quic.CvPut.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8300000

def use (s : CPU) (r : BitVec 5) (off : Nat) : Word :=
  atOffset (reg s r) off

def grantAt (s : CPU) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (use s 2 0) 8 = true
  | 24 => s.mem.canRead (use s 0 0) 8 = true
  | 4 => s.mem.canWrite (use s 2 8) 8 = true
  | 6 => s.mem.canWrite (use s 2 16) 8 = true
  | 11 => s.mem.canWrite (use s 2 24) 8 = true
  | 12 => s.mem.canWrite (use s 2 32) 8 = true
  | 13 => s.mem.canWrite (use s 2 40) 8 = true
  | 14 => s.mem.canWrite (use s 2 48) 8 = true
  | 15 => s.mem.canWrite (use s 2 56) 8 = true
  | 16 => s.mem.canWrite (use s 2 64) 8 = true
  | 17 => s.mem.canWrite (use s 2 72) 8 = true
  | 18 => s.mem.canWrite (use s 2 80) 8 = true
  | 23 => s.mem.canWrite (use s 2 88) 8 = true
  | 35 => s.mem.canWrite (use s 2 96) 8 = true
  | 40 => s.mem.canWrite (use s 2 104) 8 = true
  | 45 => s.mem.canWrite (use s 2 112) 8 = true
  | 47 => s.mem.canWrite (use s 2 120) 2 = true
  | _ => True

def scalar (base : Address) (s : CPU) (i : Nat) : CPU :=
  let finish := fun (t : CPU) => t.setPC (site base (i+1))
  let write := fun r w => finish (s.writeReg64 (g r) w)
  let branch := fun (b : Bool) dst => s.setPC (site base (if b then dst else i+1))
  match i with
  | 0 => write 3 (s.mem.read64 (use s 2 0))
  | 1 => finish (s.setPState (compareFlags (reg s 3) 154))
  | 2 => branch (ConditionHolds .CC s.pstate) 56
  | 3 => write 3 24
  | 4 => finish (s.setMem (s.mem.write64 (use s 2 8) (reg s 3)))
  | 5 => write 3 130
  | 6 => finish (s.setMem (s.mem.write64 (use s 2 16) (reg s 3)))
  | 7 => write 3 8224
  | 8 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x20200000)
  | 9 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x202000000000)
  | 10 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x2020000000000000)
  | 11 => finish (s.setMem (s.mem.write64 (use s 2 24) (reg s 3)))
  | 12 => finish (s.setMem (s.mem.write64 (use s 2 32) (reg s 3)))
  | 13 => finish (s.setMem (s.mem.write64 (use s 2 40) (reg s 3)))
  | 14 => finish (s.setMem (s.mem.write64 (use s 2 48) (reg s 3)))
  | 15 => finish (s.setMem (s.mem.write64 (use s 2 56) (reg s 3)))
  | 16 => finish (s.setMem (s.mem.write64 (use s 2 64) (reg s 3)))
  | 17 => finish (s.setMem (s.mem.write64 (use s 2 72) (reg s 3)))
  | 18 => finish (s.setMem (s.mem.write64 (use s 2 80) (reg s 3)))
  | 19 => write 3 19540
  | 20 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x20530000)
  | 21 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x2e3100000000)
  | 22 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x2c33000000000000)
  | 23 => finish (s.setMem (s.mem.write64 (use s 2 88) (reg s 3)))
  | 24 => write 0 (s.mem.read64 (use s 0 0))
  | 25 => branch (reg s 0 == 0) 31
  | 26 => write 3 29472
  | 27 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x72650000)
  | 28 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x657600000000)
  | 29 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x2072000000000000)
  | 30 => s.setPC (site base 35)
  | 31 => write 3 25376
  | 32 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x696c0000)
  | 33 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x6e6500000000)
  | 34 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x2074000000000000)
  | 35 => finish (s.setMem (s.mem.write64 (use s 2 96) (reg s 3)))
  | 36 => write 3 25923
  | 37 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x74720000)
  | 38 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x666900000000)
  | 39 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x6369000000000000)
  | 40 => finish (s.setMem (s.mem.write64 (use s 2 104) (reg s 3)))
  | 41 => write 3 29793
  | 42 => write 3 ((reg s 3 &&& 0xffffffff0000ffff) ||| 0x56650000)
  | 43 => write 3 ((reg s 3 &&& 0xffff0000ffffffff) ||| 0x726500000000)
  | 44 => write 3 ((reg s 3 &&& 0xffffffffffff) ||| 0x6669000000000000)
  | 45 => finish (s.setMem (s.mem.write64 (use s 2 112) (reg s 3)))
  | 46 => write 3 121
  | 47 => finish (s.setMem (s.mem.write16 (use s 2 120) ((reg s 3).setWidth 16)))
  | 48 => write 2 (use s 2 122)
  | 49 => write 4 32
  | 54 => write 0 0
  | 55 => s.setPC (reg s 30)
  | 56 => write 0 1
  | 57 => s.setPC (reg s 30)
  | _ => s

theorem evalScalar (base : Address) (s : CPU) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : grantAt s i.val) (outsideLoop : i.val < 50 ∨ 54 ≤ i.val) :
    (program base).evalInst instructions[i.val] s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 58 at valid
  change i < 50 ∨ 54 ≤ i at outsideLoop
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [grantAt, use, atOffset, reg, g, State.readReg64] at grant
  all_goals
    simp [instructions, scalar, Program.evalInst, execInstWithSvc, execLdr, execStr,
      execMoveWide, execAddSubImm, execAddSubShift, evalAddSub, execBitfield,
      shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, Memory.writeSized, State.advancePC, State.writeReg,
      State.writeReg64, State.setPState, State.setMem, State.setPC, State.readReg,
      pc, pcAdvance, compareFlags, reg, g, use, atOffset, grant, noCarryAdd, subCarry,
      State.readReg64, BitVec.setWidth_setWidth_of_le]
  all_goals try (split <;> simp [site, atOffset, BitVec.add_assoc])
  all_goals try (simp [site, atOffset, BitVec.add_assoc])
  all_goals try (simp [evalBitfield, BitVec.setWidth_setWidth_of_le, BitVec.truncate, BitVec.zeroExtend])
  all_goals try (congr 1 <;> bv_omega)

end Quic.CvPut.ARM64

import Proofs.QuicCertMessageARM64Loop
import Proofs.QuicCertMessageBaseline

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def use (s : CPU) (r : BitVec 5) (off : Nat) : Word :=
  atOffset (reg s r) off

def allowed (s : CPU) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (use s 1 0) 8 = true
  | 4 => s.mem.canRead (use s 1 8) 8 = true
  | 7 => s.mem.canRead (use s 1 16) 8 = true
  | 8 => s.mem.canRead (use s 1 24) 8 = true
  | 17 => s.mem.canWrite (use s 2 0) 1 = true
  | 18 => s.mem.canWrite (use s 2 1) 1 = true
  | 20 => s.mem.canWrite (use s 2 3) 1 = true
  | 22 => s.mem.canWrite (use s 2 2) 1 = true
  | 23 => s.mem.canWrite (use s 2 4) 1 = true
  | 24 => s.mem.canWrite (use s 2 5) 1 = true
  | 26 => s.mem.canWrite (use s 2 7) 1 = true
  | 28 => s.mem.canWrite (use s 2 6) 1 = true
  | 29 => s.mem.canWrite (use s 2 8) 1 = true
  | 30 => s.mem.canWrite (use s 2 10) 1 = true
  | 32 => s.mem.canWrite (use s 2 9) 1 = true
  | 38 => s.mem.canWrite (use s 2 0) 1 = true
  | 39 => s.mem.canWrite (use s 2 1) 1 = true
  | 40 => s.mem.canWrite (use s 3 0) 8 = true
  | _ => True

def scalar (base : Address) (s : CPU) (i : Nat) : CPU :=
  let finish := fun (t : CPU) => t.setPC (site base (i+1))
  let write := fun r w => finish (s.writeReg64 (g r) w)
  let flags := fun a b => finish (s.setPState (compareFlags a b))
  let branch := fun (b : Bool) dst => s.setPC (site base (if b then dst else i+1))
  let load := fun d n => write d (s.mem.read64 (use s 1 n))
  let byte := fun n (v : Byte) => finish (s.setMem (s.mem.write8 (use s 2 n) v))
  match i with
  | 0 => load 4 0
  | 1 => branch (reg s 4 == 0) 45
  | 2 => flags (reg s 4) 512
  | 3 | 6 | 10 => branch (ConditionHolds .HI s.pstate) 45
  | 4 => load 5 8
  | 5 => flags (reg s 4) (reg s 5)
  | 7 => load 5 16
  | 8 => load 6 24
  | 9 => flags (reg s 5) (reg s 6)
  | 11 => write 6 (reg s 6 - reg s 5)
  | 12 => write 7 (reg s 4 + 13)
  | 13 => flags (reg s 6) (reg s 7)
  | 14 => branch (ConditionHolds .CC s.pstate) 43
  | 15 => write 2 (reg s 2 + reg s 5)
  | 16 => write 5 11
  | 17 => byte 0 ((reg s 5).setWidth 8)
  | 18 => byte 1 0
  | 19 => write 5 (reg s 4 + 9)
  | 20 => byte 3 ((reg s 5).setWidth 8)
  | 21 | 27 => write 5 (reg s 5 >>> 8)
  | 22 => byte 2 ((reg s 5).setWidth 8)
  | 23 => byte 4 0
  | 24 => byte 5 0
  | 25 => write 5 (reg s 4 + 5)
  | 26 => byte 7 ((reg s 5).setWidth 8)
  | 28 => byte 6 ((reg s 5).setWidth 8)
  | 29 => byte 8 0
  | 30 => byte 10 ((reg s 4).setWidth 8)
  | 31 => write 5 (reg s 4 >>> 8)
  | 32 => byte 9 ((reg s 5).setWidth 8)
  | 33 => write 2 (use s 2 11)
  | 38 => byte 0 0
  | 39 => byte 1 0
  | 40 => finish (s.setMem (s.mem.write64 (reg s 3) (reg s 7)))
  | 41 => write 0 0
  | 43 => write 0 1
  | 45 => write 0 2
  | 42 | 44 | 46 => s.setPC (reg s 30)
  | _ => s

theorem evalScalar (base : Address) (s : CPU) (i : Fin words.length)
    (pc : s.pc = site base i.val) (grant : allowed s i.val) (outsideLoop : i.val < 34 ∨ 38 ≤ i.val) :
    (program base).evalInst instructions[i.val] s = scalar base s i.val := by
  obtain ⟨i, valid⟩ := i
  change i < 47 at valid
  change i < 34 ∨ 38 ≤ i at outsideLoop
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [allowed, use, atOffset, reg, g, State.readReg64] at grant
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

end Quic.CertMessage.ARM64

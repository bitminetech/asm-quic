import Expected.QuicSlotARM64
import Proofs.QuicRd8ARM64

namespace Quic.Slot.ARM64

open Arm64

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem code_decodes : DecodeExpected := by unfold DecodeExpected; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem compareCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = !(a.ult b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp [AddWithCarry64, BitVec.msb_eq_decide, BitVec.ult, BitVec.toNat_add,
    BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  omega

private theorem indexWidth (w : Word) :
    (((w.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
      (BitVec.ofNat 64 (index w)) := by
  apply BitVec.eq_of_toNat_eq
  simp [index, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem first_branch : FirstBranchExpected := by
  intro p s h3 h1
  simp [State.readReg64, RegFile.read] at h3 h1
  simp only [prefixBranch, eval, firstSegment, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp [prefixBranch, eval, firstSegment, instructions, Program.evalInst, execInstWithSvc,
    execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    execLogicalShift, evalLogical, execAddSubShift, evalAddSub, shiftVal, shift32, shift64,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.readReg32, State.writeReg32,
    State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    h3, h1, readInput, ConditionHolds, BitVec.add_assoc, compareCarry, indexWidth, Memory.readSized]
  simp only [BitVec.ult, BitVec.toNat_setWidth, index]
  have inner : (s.mem.read64 (s.regs.regs 3#5)).toNat % 4294967296 < 18446744073709551616 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [Nat.mod_eq_of_lt inner]
  split <;> simp_all

end Quic.Slot.ARM64

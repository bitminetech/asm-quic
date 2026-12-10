import Proofs.QuicNonceRISCV64Prefix

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def index (i : Nat) : Address := BitVec.ofNat 64 i
def shift (i : Nat) : Address := 56 - 8 * index i
def iterationValue (c : Context) (s : RAMMachine) (i : Nat) : Address :=
  (currentByte c s (4 + i)).zeroExtend 64 ^^^ (packetNumber c >>> ((shift i).setWidth 6).toNat)
def iterationMem (c : Context) (s : RAMMachine) (i : Nat) :=
  patchRAM s (physicalAt c (4 + i)) ((iterationValue c s i).setWidth 8)

theorem idxAdd (a : Address) (i : Nat) : a + 4 + index i = a + index (4 + i) := by
  rw [index, index, BitVec.add_assoc, BitVec.ofNat_add]
  rfl

theorem idxSucc (i : Nat) : index i + 1 = index (i + 1) := by
  simp only [index, BitVec.ofNat_add]
  rfl

theorem shiftSucc (i : Nat) : shift i + (-8) = shift (i + 1) := by
  rw [shift, shift, ← idxSucc, BitVec.mul_add]
  change 56 - 8 * index i + (-8) = 56 - (8 * index i + 8)
  bv_omega

private theorem cases8 (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem branchSign (i : Nat) (h : i < 8) : (shift (i + 1)).toInt ≥ 0 ↔ i + 1 < 8 := by
  rcases cases8 i h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shiftNat (i : Nat) (h : i < 8) : ((shift i).setWidth 6).toNat = 8 * (7 - i) := by
  rcases cases8 i h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure LoopReady (c : Context) (i : Nat) (s : RAMMachine) : Prop where
  stable : footprint c s
  pc : s.regs.get? .PC = some (pcAt c (if i < 8 then 24 else 54))
  pointer : s.regs.get? .x12 = some c.p.output
  number : s.regs.get? .x5 = some (packetNumber c)
  index : s.regs.get? .x13 = some (index i)
  shift : s.regs.get? .x14 = some (shift i)

theorem loopInitial (c : Context) : LoopReady c 0 (initial8 c) := by
  refine ⟨(initialPath c).2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initial8]
  · simpa [initial8, initial7, initial6, initial5, initial4, initial3, initial2, initial1, initial0]
      using c.outputReg
  · simp [initial8, initial7, initial6, initial5, initial4, initial3]
  · simp [initial8, initial7, index]
  · simp [initial8, shift, index]

theorem iteration (c : Context) (i : Nat) (hi : i < 8) {s : RAMMachine} (ready : LoopReady c i s) :
    ∃ states t, Path s states t ∧ LoopReady c (i + 1) t ∧
      states.map (fun m => m.regs.get? .PC) = loopOffsets.map (fun o => some (pcAt c o)) ∧
      (states[2]?.bind fun m => m.regs.get? .x15) = some (outputAt c (4 + i)) ∧
      (states[5]?.bind fun m => m.regs.get? .x15) = some (outputAt c (4 + i)) ∧
      t.mem = (iterationMem c s i).mem := by
  let a := outputAt c (4 + i)
  let old := currentByte c s (4 + i)
  let selected := packetNumber c >>> ((shift i).setWidth 6).toNat
  let value := iterationValue c s i
  let s1 := advance s (pcAt c 28) .x15 (c.p.output + 4)
  let s2 := advance s1 (pcAt c 30) .x15 a
  let s3 := advance s2 (pcAt c 34) .x16 (old.zeroExtend 64)
  let s4 := advance s3 (pcAt c 38) .x17 selected
  let s5 := advance s4 (pcAt c 42) .x16 value
  let s6 := afterWrite (patchRAM s5 (physicalAt c (4 + i)) (value.setWidth 8)) (pcAt c 46)
  let s7 := advance s6 (pcAt c 48) .x13 (index (i + 1))
  let s8 := advance s7 (pcAt c 50) .x14 (shift (i + 1))
  let t := afterWrite s8 (pcAt c (if i + 1 < 8 then 24 else 54))
  have p0 : s.regs.get? .PC = some (pcAt c 24) := by simpa [hi] using ready.pc
  have f1 : footprint c s1 := frameAdvance c ready.stable _ _ _ (by simp [ScratchRegister])
  have f2 : footprint c s2 := frameAdvance c f1 _ _ _ (by simp [ScratchRegister])
  have f3 : footprint c s3 := frameAdvance c f2 _ _ _ (by simp [ScratchRegister])
  have f4 : footprint c s4 := frameAdvance c f3 _ _ _ (by simp [ScratchRegister])
  have f5 : footprint c s5 := frameAdvance c f4 _ _ _ (by simp [ScratchRegister])
  have f6 : footprint c s6 := frameAfterWrite c
    (frame_trans f5 (frame_patch _ _ _ _ (c.separate (4 + i) (by omega)))) _
  have f7 : footprint c s7 := frameAdvance c f6 _ _ _ (by simp [ScratchRegister])
  have f8 : footprint c s8 := frameAdvance c f7 _ _ _ (by simp [ScratchRegister])
  refine ⟨[s,s1,s2,s3,s4,s5,s6,s7,s8], t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine .cons (retire_startAddress c ready.stable p0 _ ready.pointer) ?_
    have h2 := retire_addIndex c f1 (by simp [s1]) (c.p.output + 4) (by simp [s1]) (index i)
      (by simpa [s1] using ready.index)
    refine .cons (by simpa only [s2, a, outputAt, idxAdd] using h2) ?_
    have h3 := retire_readByte c f2 (by simp [s2]) (4 + i) (by omega) (by omega)
      (by simp [s2, a])
    refine .cons (by simpa [s3, old, currentByte, s2, s1] using h3) ?_
    refine .cons (retire_selectByte c f3 (by simp [s3]) (packetNumber c)
      (by simpa [s3, s2, s1] using ready.number) (shift i) (by simpa [s3, s2, s1] using ready.shift)) ?_
    refine .cons (retire_xorByte c f4 (by simp [s4]) (old.zeroExtend 64) (by simp [s4, s3]) selected (by simp [s4])) ?_
    refine .cons (retire_writeByte c f5 (by simp [s5]) (4 + i) (by omega) (by omega)
      (by simp [s5,s4,s3,s2,a]) value (by simp [s5])) ?_
    have h7 := retire_increment c f6 (by simp [s6]) (index i)
      (by simpa [s6,s5,s4,s3,s2,s1] using ready.index)
    refine .cons (by simpa only [s7, idxSucc] using h7) ?_
    have h8 := retire_decrement c f7 (by simp [s7]) (shift i)
      (by simpa [s7,s6,s5,s4,s3,s2,s1] using ready.shift)
    refine .cons (by simpa only [s8, shiftSucc] using h8) ?_
    refine .cons ?_ (.nil _)
    have last := retire_branch c f8 (by simp [s8]) (shift (i + 1)) (by simp [s8])
    by_cases hm : i + 1 < 8
    · simpa [t, hm, (branchSign i hi).mpr hm] using last
    · have negative : ¬ (shift (i + 1)).toInt ≥ 0 := fun h => hm ((branchSign i hi).mp h)
      simpa [t, hm, negative] using last
  · refine ⟨frameAfterWrite c f8 _, by simp [t], ?_, ?_, ?_, ?_⟩
    · simpa [t,s8,s7,s6,s5,s4,s3,s2,s1] using ready.pointer
    · simpa [t,s8,s7,s6,s5,s4,s3,s2,s1] using ready.number
    · simp [t,s8,s7]
    · simp [t,s8]
  · simp [loopOffsets,p0,s1,s2,s3,s4,s5,s6,s7,s8]
  · simp [s2,a]
  · simp [s5,s4,s3,s2,a]
  · rfl

end Quic.Nonce.RISCV64

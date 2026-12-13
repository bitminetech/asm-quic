import Proofs.QuicDerSigGetARM64Header

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)
open Quic.DerIntGet.ARM64 (compare32 compare64 ne64 r32 r64)

private theorem tagCompare (octet : BitVec 8) :
    ConditionHolds .NE (compare32 (octet.zeroExtend 32) 48) = decide (octet.toNat ≠ 48) := by
  have same : ConditionHolds .NE (compare32 (octet.zeroExtend 32) 48) =
      (octet != 48#8) := by
    simp [ConditionHolds, compare32, AddWithCarry32]
    bv_decide
  rw [same]
  by_cases eq : octet = 48#8
  · simp [eq]
  · have natNe : octet.toNat ≠ 48 := fun h => eq (BitVec.eq_of_toNat_eq h)
    simp [eq, natNe]

structure HeaderRegisters (s t : State) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  unchanged : ∀ i : BitVec 5, i ≠ 10 → i ≠ 11 → t.regs.read i = s.regs.read i

theorem tagGate {base integer : Address} {s : State} (image : HasImage base s.mem)
    (atStart : s.pc = address base 60) (live : s.status = .Running)
    (read : s.mem.canRead (r64 s .x0) 1 = true) :
    ∃ t, Executes base integer
      [⟨address base 60, some (r64 s .x0, 1), none⟩, ⟨address base 64, none, none⟩,
        ⟨address base 68, none, none⟩] s t ∧ HeaderRegisters s t ∧
      t.pc = address base (if (s.mem.read8 (r64 s .x0)).toNat = 48 then 72 else 188) := by
  let a := scalar base s 15
  let b := scalar base a 16
  let t := scalar base b 17
  have grant : allowed s 15 := by
    change s.mem.canRead (address (r64 s .x0) 0) 1 = true
    rwa [Quic.DerIntGet.address_zero]
  have one := step (integer := integer) image ⟨15, by decide⟩ atStart grant live
  have two := step (integer := integer) (s := a) image ⟨16, by decide⟩ (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨17, by decide⟩ (by rfl) trivial live
  have run := append one (append two three)
  change Executes base integer [observe (instructions[15]'(by decide)) s,
    observe (instructions[16]'(by decide)) a, observe (instructions[17]'(by decide)) b] s t at run
  have trace : [observe (instructions[15]'(by decide)) s,
      observe (instructions[16]'(by decide)) a, observe (instructions[17]'(by decide)) b] =
      [⟨address base 60, some (r64 s .x0,1), none⟩, ⟨address base 64, none, none⟩,
        ⟨address base 68, none, none⟩] := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, atStart]
    change [Access.mk (address base 60) (some (r64 s .x0 + 0#64, 1)) none, _, _] = _
    rw [BitVec.add_zero]
    rfl
  rw [trace] at run
  have check : ConditionHolds .NE b.pstate = decide ((s.mem.read8 (r64 s .x0)).toNat ≠ 48) := by
    have width : r32 a .x10 = (s.mem.read8 (r64 s .x0)).zeroExtend 32 := by
      simp [a, scalar, r32, State.readReg32, State.readReg64, State.setPC, State.writeReg64,
        RegFile.read, RegFile.write, BitVec.setWidth_setWidth_of_le]
    change ConditionHolds .NE (compare32 (r32 a .x10) 48) = _
    rw [width, tagCompare]
  have alternatives : t =
      if (s.mem.read8 (r64 s .x0)).toNat = 48 then b.setPC (address base 72)
      else b.setPC (address base 188) := by
    by_cases good : (s.mem.read8 (r64 s .x0)).toNat = 48 <;> simp [t, scalar, check, good]
  refine ⟨t, run, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · intro i h10 _
    have diff : i ≠ 10#5 := h10
    rw [alternatives]
    split <;> simp [b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, diff]
  · rw [alternatives]
    split <;> rfl

theorem lengthGate {base integer : Address} {s : State} {count : Nat}
    (image : HasImage base s.mem) (atStart : s.pc = address base 72) (live : s.status = .Running)
    (read : s.mem.canRead (address (r64 s .x0) 1) 1 = true)
    (n : (r64 s .x9).toNat = count) (min : 2 ≤ count) :
    ∃ t, Executes base integer
      [⟨address base 72, some (address (r64 s .x0) 1, 1), none⟩,
        ⟨address base 76, none, none⟩, ⟨address base 80, none, none⟩, ⟨address base 84, none, none⟩] s t ∧
      HeaderRegisters s t ∧
      t.pc = address base (if (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 then 88 else 188) := by
  let a := scalar base s 18
  let b := scalar base a 19
  let c := scalar base b 20
  let t := scalar base c 21
  have one := step (integer := integer) image ⟨18, by decide⟩ atStart
    (show allowed s 18 from read) live
  have two := step (integer := integer) (s := a) image ⟨19, by decide⟩ (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨20, by decide⟩ (by rfl) trivial live
  have four := step (integer := integer) (s := c) image ⟨21, by decide⟩ (by rfl) trivial live
  have run := append one (append two (append three four))
  change Executes base integer [observe (instructions[18]'(by decide)) s,
    observe (instructions[19]'(by decide)) a, observe (instructions[20]'(by decide)) b,
    observe (instructions[21]'(by decide)) c] s t at run
  have trace : [observe (instructions[18]'(by decide)) s, observe (instructions[19]'(by decide)) a,
      observe (instructions[20]'(by decide)) b, observe (instructions[21]'(by decide)) c] =
        [⟨address base 72, some (address (r64 s .x0) 1, 1), none⟩, ⟨address base 76, none, none⟩,
          ⟨address base 80, none, none⟩, ⟨address base 84, none, none⟩] := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, atStart]
    rfl
  rw [trace] at run
  have octet : (r64 b .x10).toNat = (s.mem.read8 (address (r64 s .x0) 1)).toNat := by
    change ((s.mem.read8 (address (r64 s .x0) 1)).zeroExtend 64).toNat = _
    exact Quic.DerIntGet.ARM64.byteWord _
  have size : (r64 b .x11).toNat = count - 2 := by
    change (r64 s .x9 - 2#64).toNat = _
    have le : 2#64 ≤ r64 s .x9 := by
      change 2 ≤ (r64 s .x9).toNat
      rwa [n]
    rw [BitVec.toNat_sub_of_le le, n]
    rfl
  have check : ConditionHolds .NE c.pstate =
      decide ((s.mem.read8 (address (r64 s .x0) 1)).toNat ≠ count - 2) := by
    change ConditionHolds .NE (compare64 (r64 b .x10) (r64 b .x11)) = _
    rw [ne64, octet, size]
  have alternatives : t =
      if (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 then c.setPC (address base 88)
      else c.setPC (address base 188) := by
    by_cases good : (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 <;>
      simp [t, scalar, check, good]
  refine ⟨t, run, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · intro i h10 h11
    have diff10 : i ≠ 10#5 := h10
    have diff11 : i ≠ 11#5 := h11
    rw [alternatives]
    split <;> simp [c, b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, diff10, diff11]
  · rw [alternatives]
    split <;> rfl

end Quic.DerSigGet.ARM64

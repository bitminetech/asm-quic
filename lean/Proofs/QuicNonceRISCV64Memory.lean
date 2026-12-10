import Proofs.QuicNonceRISCV64Iteration
import Proofs.QuicNonceReference

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem apartAddr (p : Address) (i j : Nat) (hi : i < 16) (hj : j < 16)
    (ne : i ≠ j) : (p + BitVec.ofNat 64 i).toNat ≠ (p + BitVec.ofNat 64 j).toNat := by
  intro h
  apply ne
  have il : i < 2^64 := by omega
  have jl : j < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt il, Nat.mod_eq_of_lt jl] at h
  have bound := p.isLt
  omega

private theorem patch32Byte (s : RAMMachine) (p : Address) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (patch32 s p v).mem[(p + BitVec.ofNat 64 i).toNat]? = some ((v >>> (8 * i)).setWidth 8) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;>
    simp only [patch32, show List.range 4 = [0,1,2,3] by decide, List.foldl_cons, List.foldl_nil]
  all_goals
    repeat first
      | rw [patchRAM_outside _ _ _ _ (apartAddr p _ _ (by decide) (by decide) (by decide))]
      | exact patchRAM_at _ _ _

private theorem mappedByte (m : LinuxMapping) (a : Address) (n i : Nat) (hi : i < n) :
    ((mappedBytes m a n >>> (8 * i)).setWidth 8) = m.byteAt (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have eq : i = 0 := by omega
      subst i
      simp [mappedBytes, BitVec.ushiftRight_zero, BitVec.add_zero]
    | succ n =>
      cases i with
      | zero =>
        apply BitVec.eq_of_getLsbD_eq
        intro k
        by_cases hk : k < 8
        · simp [mappedBytes, BitVec.getLsbD_append, hk, BitVec.add_zero]
        · simp [BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ k)]
      | succ i =>
        have h := ih (a + 1#64) i (by omega)
        have address : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]
        rw [address] at h
        rw [← h]
        apply BitVec.eq_of_getLsbD_eq
        intro k
        have large : ¬ 8 * (i + 1) + k < 8 := by omega
        have cancel : 8 * (i + 1) + k - 8 = 8 * i + k := by omega
        simp only [mappedBytes, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_append, large, if_false, cancel, implies_true]

def ivByte (c : Context) (i : Nat) := c.mapping.byteAt (c.p.keys + BitVec.ofNat 64 (16 + i))

private theorem rawInitMemory (c : Context) :
    (initial8 c).mem =
      (patch32 (patch32 (patchWord c.p.entry c.p.physical (lowIV c))
        (c.p.physical + 8#64) ((highIV c).zeroExtend 64 |>.setWidth 32))
        (c.p.physical + 12#64) 0).mem := rfl

theorem initialMemory (c : Context) (i : Nat) (hi : i < 16) :
    (initial8 c).mem[(physicalAt c i).toNat]? =
      some (if i < 12 then ivByte c i else 0) := by
  rw [rawInitMemory]
  by_cases small : i < 12
  · rw [if_pos small, patch32Outside]
    · by_cases lo : i < 8
      · rw [patch32Outside]
        · rw [physicalAt, patchWord_byte _ _ _ _ lo, lowIV, mappedByte _ _ _ _ lo]
          simp only [ivByte, BitVec.add_assoc, BitVec.ofNat_add]
          rfl
        · intro j hj
          change (physicalAt c i).toNat ≠ ((c.p.physical + BitVec.ofNat 64 8) + BitVec.ofNat 64 j).toNat
          rw [shiftedPhysical]
          exact apartAddr _ _ _ hi (by omega) (by omega)
      · have j : i - 8 < 4 := by omega
        have eq : 8 + (i - 8) = i := by omega
        have addr := shiftedPhysical c 8 (i - 8)
        rw [eq] at addr
        rw [← addr, patch32Byte _ _ _ _ j]
        rw [show ((highIV c).zeroExtend 64).setWidth 32 = highIV c by
          apply BitVec.eq_of_getLsbD_eq
          intro bit
          simp]
        rw [highIV, mappedByte _ _ _ _ j]
        have address : c.p.keys + 24#64 + BitVec.ofNat 64 (i - 8) =
            c.p.keys + BitVec.ofNat 64 (16 + i) := by
          have offsets : 24 + (i - 8) = 16 + i := by omega
          have same := congrArg (BitVec.ofNat 64) offsets
          simpa only [BitVec.add_assoc, BitVec.ofNat_add] using congrArg (c.p.keys + ·) same
        change some (c.mapping.byteAt (c.p.keys + 24#64 + BitVec.ofNat 64 (i - 8))) =
          some (ivByte c i)
        rw [address, ivByte]
    · intro j hj
      change (physicalAt c i).toNat ≠ ((c.p.physical + BitVec.ofNat 64 12) + BitVec.ofNat 64 j).toNat
      rw [shiftedPhysical]
      exact apartAddr _ _ _ hi (by omega) (by omega)
  · have j : i - 12 < 4 := by omega
    have eq : 12 + (i - 12) = i := by omega
    have addr := shiftedPhysical c 12 (i - 12)
    rw [eq] at addr
    rw [if_neg small, ← addr, patch32Byte _ _ _ _ j]
    simp

theorem initialFrame (c : Context) (a : Nat)
    (apart : ∀ i, i < 16 → a ≠ (physicalAt c i).toNat) :
    (initial8 c).mem[a]? = c.p.entry.mem[a]? := by
  have separate (d i : Nat) (hi : d + i < 16) :
      a ≠ ((c.p.physical + BitVec.ofNat 64 d) + BitVec.ofNat 64 i).toNat := by
    rw [shiftedPhysical]
    exact apart _ hi
  rw [rawInitMemory]
  rw [patch32Outside _ _ _ _ (fun i hi => separate 12 i (by omega)),
    patch32Outside _ _ _ _ (fun i hi => separate 8 i (by omega)),
    patchWord_outside _ _ _ _ (fun i hi => apart i (by omega))]

def desired (c : Context) (processed i : Nat) : BitVec 8 :=
  if i < 12 then
    if 4 ≤ i ∧ i < 4 + processed then ivByte c i ^^^ ((packetNumber c >>> (8 * (11 - i))).setWidth 8)
    else ivByte c i
  else 0

theorem initialDesired (c : Context) (i : Nat) (hi : i < 16) :
    (initial8 c).mem[(physicalAt c i).toNat]? = some (desired c 0 i) := by
  rw [initialMemory c i hi]
  have no : ¬ (4 ≤ i ∧ i < 4) := by omega
  simp [desired, no]

theorem desiredStep (c : Context) (s : RAMMachine) (i : Nat) (hi : i < 8)
    (known : ∀ j, j < 16 → s.mem[(physicalAt c j).toNat]? = some (desired c i j))
    (j : Nat) (hj : j < 16) :
    (iterationMem c s i).mem[(physicalAt c j).toNat]? = some (desired c (i + 1) j) := by
  by_cases hit : j = 4 + i
  · subst j
    have old := known (4 + i) (by omega)
    have bounds : 4 + i < 12 := by omega
    have inside : 4 ≤ 4 + i ∧ 4 + i < 4 + (i + 1) := by omega
    have shiftSame : 7 - i = 11 - (4 + i) := by omega
    rw [iterationMem, patchRAM_at]
    simp only [desired, bounds, if_true, inside, iterationValue, currentByte, old, Option.getD_some,
      BitVec.setWidth_xor, shiftNat i hi, shiftSame]
    simp
  · have apart : (physicalAt c j).toNat ≠ (physicalAt c (4 + i)).toNat :=
      apartAddr _ _ _ hj (by omega) hit
    rw [iterationMem, patchRAM_outside _ _ _ _ apart, known j hj]
    have same : (4 ≤ j ∧ j < 4 + i) ↔ (4 ≤ j ∧ j < 4 + (i + 1)) := by omega
    simp only [desired, same]

theorem desiredFinal (c : Context) (i : Fin 16) :
    desired c 8 i.val = (outputByte (iv c) (number c) i).toBitVec := by
  rw [show number c = UInt64.ofBitVec (packetNumber c) by rfl, outputBits]
  unfold desired
  by_cases inside : i.val < 12
  · simp only [inside, if_true, dif_pos]
    have byte : ((iv c)[i.val]'inside).toBitVec = ivByte c i.val := by simp [iv, ivByte]
    rw [byte]
    by_cases after : 4 ≤ i.val
    · simp [after]
    · have zero : ((packetNumber c >>> (8 * (11 - i.val))).setWidth 8) = 0 := by
        have wide : 64 ≤ 8 * (11 - i.val) := by omega
        simp [BitVec.ushiftRight_eq_zero wide]
      simp [after, zero]
  · simp [inside]

end Quic.Nonce.RISCV64

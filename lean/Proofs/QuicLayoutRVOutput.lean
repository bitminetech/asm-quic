import Proofs.QuicLayoutRVStore

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def publishWords (m : RAMMachine) (p : Address) : List Address → RAMMachine
  | [] => m
  | w :: rest => publishWords (patchWord m p w) (p + 8) rest

def resultWords (r : Result) : List Address :=
  [BitVec.ofNat 64 r.stateSize, BitVec.ofNat 64 r.connectionOffset,
    BitVec.ofNat 64 r.streamOffset, BitVec.ofNat 64 r.heapOffset]

def finalMemory (c : Context) (s : RAMMachine) (outcome : Outcome) :=
  match outcome with
  | .layout r => (publishWords s c.physical (resultWords r)).mem
  | _ => s.mem

private theorem shiftOffset (p : Address) (i : Nat) :
    (p + 8) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i)]
  rfl

private theorem wordsFrame (m : RAMMachine) (p : Address) (index : Nat) (xs : List Address)
    (outside : ∀ i, i < xs.length * 8 → index ≠ (p + BitVec.ofNat 64 i).toNat) :
    (publishWords m p xs).mem[index]? = m.mem[index]? := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x rest ih =>
    rw [publishWords, ih]
    · exact patchWord_outside _ _ _ _ (fun i hi => outside i (by simp; omega))
    · intro i hi
      rw [shiftOffset]
      exact outside (i + 8) (by simp; omega)

private theorem unequalOffsets (p : Address) (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (different : i ≠ j) : (p + BitVec.ofNat 64 i).toNat ≠ (p + BitVec.ofNat 64 j).toNat := by
  intro eq
  have same := BitVec.eq_of_toNat_eq eq
  have cancel := congrArg (fun x : Address => x - p) same
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at cancel
  apply different
  have nats := congrArg BitVec.toNat cancel
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using nats

private theorem wordsByte (m : RAMMachine) (p : Address) (xs : List Address) (i : Nat)
    (inside : i < xs.length * 8) (valid : xs.length * 8 ≤ 2^64) :
    (publishWords m p xs).mem[(p + BitVec.ofNat 64 i).toNat]? =
      some (xs[i / 8]!.extractLsb' (8 * (i % 8)) 8) := by
  induction xs generalizing m p i with
  | nil => simp at inside
  | cons w rest ih =>
    by_cases head : i < 8
    · rw [publishWords, wordsFrame]
      · rw [patchWord_byte _ _ _ _ head]
        simp only [Nat.div_eq_of_lt head, Nat.mod_eq_of_lt head, List.getElem!_cons_zero]
        congr 1
      · intro j hj
        rw [shiftOffset]
        exact unequalOffsets p i (j+8) (by omega) (by simp at valid; omega) (by omega)
    · have small : i - 8 < rest.length * 8 := by simp at inside; omega
      have within : rest.length * 8 ≤ 2^64 := by simp at valid; omega
      have addr : p + BitVec.ofNat 64 i = (p + 8) + BitVec.ofNat 64 (i - 8) := by
        rw [shiftOffset, show i - 8 + 8 = i by omega]
      have div : i / 8 = (i - 8) / 8 + 1 := by omega
      have rem : i % 8 = (i - 8) % 8 := by omega
      rw [publishWords, addr, ih _ _ _ small within, div, rem]
      rfl

private theorem resultIndex (c : Context) (i : Nat) :
    physicalIndex c (c.outputPtr + BitVec.ofNat 64 i) =
      (c.physical + BitVec.ofNat 64 i).toNat := by
  simp only [physicalIndex, BitVec.add_comm c.outputPtr, BitVec.add_sub_cancel]

private theorem indexInjective (c : Context) (a b : Address) :
    physicalIndex c a = physicalIndex c b → a = b := by
  intro same
  have eq := BitVec.eq_of_toNat_eq same
  change c.physical + (a - c.outputPtr) = c.physical + (b - c.outputPtr) at eq
  bv_omega

theorem output_success {load : Load .linuxRV} {s t : State} (r : Result)
    (bounds : r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧
      r.streamOffset < 2^64 ∧ r.heapOffset < 2^64)
    (layout : t.machine.mem = finalMemory s.context s.machine (.layout r))
    (context : t.context = s.context) :
    registered.output load s t (.layout r) := by
  change (∀ a, (∀ i, i < resultSize → a ≠ s.context.outputPtr + BitVec.ofNat 64 i) →
      (t.machine.mem[physicalIndex t.context a]?).map UInt8.ofBitVec =
        (s.machine.mem[physicalIndex s.context a]?).map UInt8.ofBitVec) ∧
    (∀ i, 2^64 ≤ i → t.machine.mem[i]? = s.machine.mem[i]?) ∧
    (∀ i, i < resultSize →
      (t.machine.mem[physicalIndex t.context (s.context.outputPtr + BitVec.ofNat 64 i)]?).map
        UInt8.ofBitVec = some (resultByte r i))
  rw [layout, context]
  constructor
  · intro a outside
    rw [finalMemory, wordsFrame]
    intro i hi eq
    apply outside i hi
    exact indexInjective _ _ _ (eq.trans (resultIndex _ _).symm)
  constructor
  · intro i big
    apply wordsFrame
    intro j _ eq
    have inside := (s.context.physical + BitVec.ofNat 64 j).isLt
    omega
  · intro i inside
    rw [resultIndex, finalMemory, wordsByte _ _ _ _ inside (by change 32 ≤ 2^64; decide)]
    simp only [Option.map_some, Option.some.injEq]
    have toLE_extract (v : Address) (j : Nat) (h : j < 8) :
        (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
          UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
      apply UInt8.toNat_inj.mp
      simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have j := Nat.mod_lt i (by decide : 0 < 8)
    have slots : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by
      unfold resultSize at inside
      omega
    obtain ⟨a,b,c,d⟩ := bounds
    rcases slots with k | k | k | k <;> simp only [resultWords, resultByte, k]
    · rw [← toLE_extract _ _ j]; simp [Nat.mod_eq_of_lt a]
    · rw [← toLE_extract _ _ j]; simp [Nat.mod_eq_of_lt b]
    · rw [← toLE_extract _ _ j]; simp [Nat.mod_eq_of_lt c]
    · rw [← toLE_extract _ _ j]; simp [Nat.mod_eq_of_lt d]

end Quic.Layout.RISCV64

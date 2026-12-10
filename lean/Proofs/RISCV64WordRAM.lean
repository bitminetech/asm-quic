import Models.RISCV64WordRAM
import Proofs.RISCV64LinuxRAM
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.RISCV64.WordRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

/- Aligned-page and virtual-write proofs adapted from the pinned sibling
asm-discv5 Discv5IPLANRISCV64RAM and Discv5BucketRISCV64RAM. -/
theorem read_word_aligned (address : Address) (aligned : address.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr address) 8 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 8 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 8 = Int.ofNat (address.toNat % 8) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 8)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem read_word_single_page (s : RAMMachine) (address : Address) (aligned : address.toNat % 8 = 0) :
    (split_on_page_boundary address 8).run s = .ok (8, 0) s := by
  have low : address &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^3 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(8 : Nat) : Int)) 1 = address + 7#64 := by
    change address + 8#64 - 1#64 = address + 7#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 7#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 7#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(8 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result


theorem virtualWordWrite {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0) (word : Address) :
    (vmem_write_addr (.Virtaddr address) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := read_word_single_page s address aligned
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 63 0 = word := by
    change word.extractLsb' 0 64 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]


/-- The word store leaves every physical byte outside its eight-byte footprint unchanged. -/
theorem patchWord_outside (s : RAMMachine) (physical value : Address) (index : Nat)
    (outside : ∀ i, i < 8 → index ≠ (physical + BitVec.ofNat 64 i).toNat) :
    (patchWord s physical value).mem[index]? = s.mem[index]? := by
  have loop (xs : List Nat) (m : RAMMachine)
      (h : ∀ i ∈ xs, index ≠ (physical + BitVec.ofNat 64 i).toNat) :
      (xs.foldl (fun q i => patchRAM q (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) m).mem[index]? = m.mem[index]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (by intro j hj; exact h j (by simp [hj]))]
      exact patchRAM_outside _ _ _ _ (h i (by simp))
  apply loop
  intro i hi
  exact outside i (List.mem_range.mp hi)

/-- An output word disjoint from the protected physical footprint preserves
its controls and memory, so platform grants can be transported. -/
theorem frame_patchWord (footprint : Nat → Prop) (s : RAMMachine)
    (physical value : Address)
    (separate : ∀ i, i < 8 → ¬ footprint (physical + BitVec.ofNat 64 i).toNat) :
    ProtectedFrame footprint s (patchWord s physical value) := by
  have loop (xs : List Nat) (m : RAMMachine)
      (h : ∀ i ∈ xs, ¬ footprint (physical + BitVec.ofNat 64 i).toNat) :
      ProtectedFrame footprint m
        (xs.foldl (fun q i => patchRAM q (physical + BitVec.ofNat 64 i)
          ((value >>> (8 * i)).setWidth 8)) m) := by
    induction xs generalizing m with
    | nil => exact frame_refl footprint m
    | cons i rest ih =>
      simp only [List.foldl_cons]
      exact frame_trans (frame_patch footprint m _ _ (h i (by simp)))
        (ih _ (by intro j hj; exact h j (by simp [hj])))
  apply loop
  intro i hi
  exact separate i (List.mem_range.mp hi)

/-- Every byte of the stored word has its little-endian value. -/
theorem patchWord_byte (s : RAMMachine) (physical value : Address) (i : Nat) (hi : i < 8) :
    (patchWord s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  have sep (j k : Nat) (hj : j < 8) (hk : k < 8) (hne : j ≠ k) :
      (physical + BitVec.ofNat 64 j).toNat ≠ (physical + BitVec.ofNat 64 k).toNat := by
    intro eq
    have jl : j < 2^64 := by omega
    have kl : k < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl,
      Nat.mod_eq_of_lt kl] at eq
    have bound := physical.isLt
    omega
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [patchWord, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
    List.foldl_cons, List.foldl_nil]
  ·
    rw [patchRAM_outside _ _ _ _ (sep 0 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 6 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 5 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 4 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 3 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 2 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 0 1 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 0) ((value >>> (8 * 0)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 1 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 1 6 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 1 5 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 1 4 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 1 3 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 1 2 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 1) ((value >>> (8 * 1)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 2 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 2 6 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 2 5 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 2 4 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 2 3 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 2) ((value >>> (8 * 2)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 3 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 3 6 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 3 5 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 3 4 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 3) ((value >>> (8 * 3)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 4 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 4 6 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 4 5 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 4) ((value >>> (8 * 4)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 5 7 (by decide) (by decide) (by decide))]
    rw [patchRAM_outside _ _ _ _ (sep 5 6 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 5) ((value >>> (8 * 5)).setWidth 8)
  ·
    rw [patchRAM_outside _ _ _ _ (sep 6 7 (by decide) (by decide) (by decide))]
    exact patchRAM_at _ (physical + BitVec.ofNat 64 6) ((value >>> (8 * 6)).setWidth 8)
  ·
    exact patchRAM_at _ (physical + BitVec.ofNat 64 7) ((value >>> (8 * 7)).setWidth 8)

end Quic.RISCV64.WordRAM

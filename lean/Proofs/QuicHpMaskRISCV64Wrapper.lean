import Expected.QuicHpMaskRISCV64Wrapper
import Proofs.QuicHpMaskRISCV64Sequence
import Proofs.QuicHpMaskRISCV64Status
import Proofs.QuicHpMaskRISCV64Link
import Proofs.QuicHpMaskRISCV64Copy
import Proofs.QuicHpMaskComposition

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

-- Byte lemmas for the ordinary little-endian RAM word patch, from RISCV64WordRAM.
private theorem patchWord_outside (s : RAMMachine) (physical value : Address) (index : Nat)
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

private theorem patchWord_byte (s : RAMMachine) (physical value : Address) (i : Nat) (hi : i < 8) :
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

private theorem copy_byte (base : Address) (s : RAMMachine) (a b lo hi : Address)
    (distinct : ∀ i j : Nat, i < 8 → j < 8 →
      (a + BitVec.ofNat 64 i).toNat ≠ (b + BitVec.ofNat 64 j).toNat) (i : Fin 16) :
    (copyState base s a b lo hi).mem[(patchAddress a b i).toNat]? =
      some (publishByte lo hi i) := by
  unfold patchAddress publishByte
  split
  · rename_i h
    change (patchWord _ b hi).mem[(a + BitVec.ofNat 64 i.val).toNat]? = _
    rw [patchWord_outside _ _ _ _ (fun j hj => distinct i.val j h hj)]
    exact patchWord_byte _ a lo i.val h
  · rename_i h
    have bound := i.isLt
    exact patchWord_byte _ b hi (i.val - 8) (by omega)

set_option maxHeartbeats 2000000 in
theorem wrapper : WrapperExpected := by
  intro slide code exec runs s beforeCall outer entry memory physical setup callLive callAligned
    callEq args entryMemory ready key counter zeros guarantee callee post
  have setupReplay := (prefix_and_restore (base slide) s beforeCall).1 setup
  obtain ⟨callPC, callISA, callPad, callFetch⟩ := callLive
  have call := linked_call slide beforeCall callPC callISA callPad callFetch callAligned
  obtain ⟨trace, exit, execution⟩ := guarantee.finishes entry ready
  obtain ⟨returned, calleeRuns, returnedPC, returnedSP, returnedStatus, returnedMemory⟩ :=
    callee args entryMemory trace exit execution
  obtain ⟨statusZero, aes⟩ :=
    ctr_mask profile slide code exec entry trace exit _ _ guarantee ready execution key counter zeros
  have atStatus : returned.regs.get? .x10 = some 0#64 := returnedStatus.trans (congrArg some statusZero)
  have postReady := post trace exit returned execution calleeRuns returnedPC returnedSP returnedStatus returnedMemory
  obtain ⟨statusPC, statusISA, statusPad, statusFetch⟩ := postReady.branch
  have status := status_branch (base slide) returned 0 statusPC atStatus statusISA statusPad statusFetch postReady.skipEven
  obtain ⟨a, b, lo, hi, pair, distinct, copyReady, returnReady⟩ := postReady.copy
  have copied := mask_copy (base slide) (branchState (base slide) returned 0) a b lo hi copyReady
  obtain ⟨r, restoreReady, restoreMem, restoreSP, restoreStatus, popLive, returnLive, ra, retPad, aligned⟩ :=
    returnReady.restored
  let popped := loaded (base slide) stackPop r .x2 outer.sp
  have stackEq : outer.sp - 208#64 + 208#64 = outer.sp := BitVec.sub_add_cancel _ _
  have pop : Replay (base slide) r 1 popped := by
    simpa only [stackEq] using stack_pop (base slide) r (outer.sp - 208#64) popLive restoreSP
  have restores := (prefix_and_restore (base slide) _ r).2 restoreReady
  have ret := wrapper_return (base slide) popped outer.returnPC returnLive ra retPad aligned
  refine ⟨returned, returnState (base slide) popped outer.returnPC, setupReplay.append call, calleeRuns,
    status.append (copied.append (restores.append (pop.append ret))), ?_, ?_, ?_, ?_⟩
  · exact read_put _ _ _
  · unfold returnState popped loaded staged
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold returnState popped loaded staged
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact restoreStatus
  · intro i
    change r.mem[(physical (outer.mask + BitVec.ofNat 64 i.val)).toNat]? = _
    obtain ⟨address, byte⟩ := pair i
    rw [restoreMem, address, copy_byte _ _ _ _ _ _ distinct]
    rw [aes] at byte
    exact congrArg some (congrArg UInt8.toBitVec byte)

end Quic.HpMask.RISCV64

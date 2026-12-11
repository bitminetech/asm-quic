import Expected.QuicSetLossTimerX86_64EntryScan
import Proofs.QuicSetLossTimerX86_64LossScan
import Proofs.QuicSetLossTimerX86_64Setup

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (address)
open Quic.CloseTimer.X86_64 (foldRead subApart)

set_option maxRecDepth 4096

private theorem prologueFrame (s : Cpu) (region : Val) (width : Nat)
    (frame : apart region width (timerStack s) 64) :
    ∀ i, i < width →
    (((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
      (s.regs.rsp - 56 + 16) s.regs.rsi).read (address region i) =
      s.mem.read (address region i) := by
  have slot (j : Nat) (hj : j+8 ≤ 64) :
      apart region width (timerStack s + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart frame (i := 0) (j := j)
      (m := width) (n := 8) (by omega) hj
  intro i hi
  let stores := prologueStores s ++ [(s.regs.rsp - 56 + 16, s.regs.rsi)]
  have folded : stores.foldl (fun m (a, v) => m.writeSize .q a v) s.mem =
      ((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
        (s.regs.rsp - 56 + 16) s.regs.rsi := by simp [stores]
  rw [← folded]
  apply foldRead stores region width s.mem _ i hi
  intro p hp
  simp [stores, prologueStores] at hp
  have at8 : timerStack s + BitVec.ofNat 64 56 = s.regs.rsp - 8 := by unfold timerStack; bv_omega
  have at16 : timerStack s + BitVec.ofNat 64 48 = s.regs.rsp - 16 := by unfold timerStack; bv_omega
  have at24 : timerStack s + BitVec.ofNat 64 40 = s.regs.rsp - 24 := by unfold timerStack; bv_omega
  have at32 : timerStack s + BitVec.ofNat 64 32 = s.regs.rsp - 32 := by unfold timerStack; bv_omega
  have clock : timerStack s + BitVec.ofNat 64 24 = s.regs.rsp - 56 + 16 := by unfold timerStack; bv_omega
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simpa only [at8] using slot 56 (by decide)
  · simpa only [at16] using slot 48 (by decide)
  · simpa only [at24] using slot 40 (by decide)
  · simpa only [at32] using slot 32 (by decide)
  · simpa only [clock] using slot 24 (by decide)

private theorem dropUnset (word : Val) : earlier word unset = word := by
  unfold earlier
  by_cases h : word.toNat < unset.toNat
  · simp [h]
  · rw [if_neg h]
    apply BitVec.eq_of_toNat_eq
    have w := word.isLt
    have hi : unset.toNat = 2^64 - 1 := by decide
    omega

private theorem expectedLoss (s : Cpu) :
    initialLoss s =
      earlier (s.mem.readSize .q (lossSlot s.regs.rdi 2))
        (earlier (s.mem.readSize .q (lossSlot s.regs.rdi 1)) (s.mem.readSize .q (lossSlot s.regs.rdi 0))) := rfl

theorem entry_scan_equal : EntryScanExpected := by
  intro base s e
  have stack8 : timerStack s + BitVec.ofNat 64 8 = s.regs.rsp - 56 := by unfold timerStack; bv_omega
  have atStack : s.regs.rsp - 56 - 8 = timerStack s := by
    unfold timerStack
    rw [BitVec.sub_sub]
    rfl
  have frame56 : apart base image.length (s.regs.rsp - 56) 56 := by
    simpa only [BitVec.add_zero, stack8] using subApart e.timerFrame (i := 0) (j := 8)
      (m := image.length) (n := 56) (by omega) (by decide)
  obtain ⟨first, u, head, headLength, pc, live, regs, uMem, uImg⟩ :=
    enter_loss_scan_equal base s e.live e.pc e.timerImage frame56
  have uStack : u.regs.rsp - 8 = timerStack s := by rw [regs]; exact atStack
  have img : Quic.Space.X86_64.memoryImage (spaceBase base) u.mem = Quic.Space.Registered.image .linuxX86 := by
    rw [uMem, ← e.leafImage]
    unfold Quic.Space.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (prologueFrame s _ _ e.leafFrame i (List.mem_range.mp hi))
  have narrow (a : Val) (width : Nat) (h : apart a width (timerStack s) 64) :
      apart a width (u.regs.rsp - 8) 24 := by
    rw [uStack]
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := 0)
      (m := width) (n := 24) (by omega) (by decide)
  have uEntry : LossScanEntry base u := by
    refine ⟨⟨live, pc, uImg, img, narrow _ _ e.timerFrame, narrow _ _ e.leafFrame,
      ?_, e.space, e.continuation⟩, e.branch, e.again, ?_, ?_, ?_⟩
    · rw [regs]
      change (0 : Val).toNat < 3
      decide
    · rw [regs]
    · rw [regs]
      change (-1 : Val) = unset
      decide
    · intro i
      refine narrow _ _ ?_
      rw [regs]
      exact e.lossFrame i
  obtain ⟨rest, t, scan, lower, upper, donePC, alive, rsp, conn, index, minimum, frame⟩ :=
    loss_scan_equal base u uEntry
  refine ⟨first ++ rest, t, .timer head scan, ?_, ?_, donePC, alive, ?_, ?_, index, ?_, ?_⟩
  · simp [List.length_append, headLength]; omega
  · simp [List.length_append, headLength]; omega
  · rw [rsp, regs]
  · rw [conn, regs]
  · rw [minimum, expectedLoss]
    unfold scanMinimum
    have read (i : Fin 3) : u.mem.readSize .q (lossSlot u.regs.rbx (BitVec.ofNat 64 i.val)) =
        s.mem.readSize .q (lossSlot s.regs.rdi (BitVec.ofNat 64 i.val)) := by
      rw [regs, uMem]
      apply Mem.readN_congr
      exact prologueFrame s _ _ (e.lossFrame i)
    change earlier (u.mem.readSize .q (lossSlot u.regs.rbx (BitVec.ofNat 64 (2 : Fin 3).val)))
      (earlier (u.mem.readSize .q (lossSlot u.regs.rbx (BitVec.ofNat 64 (1 : Fin 3).val)))
        (earlier (u.mem.readSize .q (lossSlot u.regs.rbx (BitVec.ofNat 64 (0 : Fin 3).val))) unset)) = _
    rw [read 2, read 1, read 0, dropUnset]
    rfl
  · intro p outside
    rw [frame p (narrow _ _ outside), uMem]
    have same := prologueFrame s p 1 outside 0 (by decide)
    simpa only [address, BitVec.add_zero] using same

end Quic.SetLossTimer.X86_64

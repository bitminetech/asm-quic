import Expected.QuicSetLossTimerRFCRISCV64RestoreTail
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicSetLossTimerRFCRISCV64Restore
import Proofs.QuicSetLossTimerRFCRISCV64StackRelease
import Proofs.QuicSetLossTimerRFCRISCV64Return

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem restoreAt (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine) (i : Fin 5)
    (pc : (beforeRestore mapping base sp i.val s).regs.get? .PC =
      some (base + BitVec.ofNat 64 (restoreOffset i)))
    (stack : (beforeRestore mapping base sp i.val s).regs.get? .x2 = some sp)
    (lease : RestoreLease mapping base sp (beforeRestore mapping base sp i.val s) i) :
    Fetched base (beforeRestore mapping base sp i.val s)
      [(base + BitVec.ofNat 64 (restoreOffset i), some (stackSlot sp i, 8), none)]
      (beforeRestore mapping base sp (i.val + 1) s) := by
  obtain ⟨_, step, rfl⟩ := restore_mapped_equal mapping base sp _ i lease.status lease.mode
    pc stack lease.aligned lease.feature lease.fetch lease.unmasked lease.atStatus lease.mprv
    lease.user lease.translated lease.ram lease.alignment
  simpa only [beforeRestore, dif_pos i.isLt] using step

private theorem restoredSP (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine)
    (i : Fin 5) (stack : (beforeRestore mapping base sp i.val s).regs.get? .x2 = some sp) :
    (beforeRestore mapping base sp (i.val + 1) s).regs.get? .x2 = some sp := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have h := i.isLt
    simp only [Fin.ext_iff]
    omega
  rw [beforeRestore, dif_pos i.isLt]
  refine (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .PC)).trans ?_
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    exact (read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans stack)

theorem restore_tail_equal : RestoreTailExpected := by
  intro mapping base sp s loaded released stage jump initialPC initialSP lease
    alignRelease alignReturn alignJump zcaRelease zcaReturn zcaStage zicStage fetchRelease fetchReturn
  have step0 := restoreAt mapping base sp s 0 initialPC
    initialSP (lease 0)
  have sp1 := restoredSP mapping base sp s 0 initialSP
  have step1 := restoreAt mapping base sp s 1 (read_put _ _ _)
    sp1 (lease 1)
  have sp2 := restoredSP mapping base sp s 1 sp1
  have step2 := restoreAt mapping base sp s 2 (read_put _ _ _)
    sp2 (lease 2)
  have sp3 := restoredSP mapping base sp s 2 sp2
  have step3 := restoreAt mapping base sp s 3 (read_put _ _ _)
    sp3 (lease 3)
  have sp4 := restoredSP mapping base sp s 3 sp3
  have step4 := restoreAt mapping base sp s 4 (read_put _ _ _)
    sp4 (lease 4)
  have sp5 := restoredSP mapping base sp s 4 sp4
  obtain ⟨_, release, rfl⟩ := stack_release_equal mapping base sp loaded (read_put _ _ _)
    sp5 alignRelease zcaRelease fetchRelease
  have link : released.regs.get? .x1 = some jump := by
    change (put (put (put loaded .nextPC (base + 346)) .x2 (sp + 64)) .PC
      (base + 346)).regs.get? .x1 = some jump
    repeat first | apply Eq.trans (read_put_other _ _ _ _ (by decide)) | exact read_put _ _ _
  obtain ⟨_, jumpStep, rfl⟩ := return_equal mapping base jump released (read_put _ _ _) link
    alignReturn alignJump zcaReturn zcaStage zicStage fetchReturn
  refine ⟨_, step0.append (step1.append (step2.append (step3.append (step4.append
    (release.append jumpStep))))), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    repeat first
    | exact read_put _ _ _
    | apply Eq.trans (read_put_other _ _ _ _ (by decide))
    | rfl

end Quic.SetLossTimer.RFC9002.RISCV64

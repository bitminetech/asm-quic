import Expected.QuicHpMaskRISCV64Copy
import Proofs.QuicHpMaskRISCV64Memory

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem wordRegs (s : RAMMachine) (physical word : Address) :
    (patchWord s physical word).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

set_option maxHeartbeats 1200000 in
theorem mask_copy : CopyExpected := by
  intro base s physicalLo physicalHi lo hi ready
  let loState := loaded base copyLoadLo s .x5 lo
  let hiState := loaded base copyLoadHi loState .x6 hi
  let storeLo := stored base copyStoreLo hiState physicalLo lo
  have loLoad : Replay base s 1 loState := by
    refine one_fallthrough (site := copyLoadLo)
      (List.getElem_mem (l := sites) (n := 34) (by decide)) ready.liveLo ?_ ?_
    · exact load_effect _ (.Regidx 2) (.Regidx 5) 176 lo _ ready.readLo rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have hiLoad : Replay base loState 1 hiState := by
    refine one_fallthrough (site := copyLoadHi)
      (List.getElem_mem (l := sites) (n := 35) (by decide)) ready.liveHi ?_ ?_
    · exact load_effect _ (.Regidx 2) (.Regidx 6) 184 hi _ ready.readHi rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have loStore : Replay base hiState 1 storeLo := by
    refine one_fallthrough (site := copyStoreLo)
      (List.getElem_mem (l := sites) (n := 36) (by decide)) ready.liveWriteLo ?_ ?_
    · apply store_effect _ (.Regidx 5) (.Regidx 18) 0 lo _ _ ready.writeLo
      have reg : (staged base copyStoreLo hiState).regs.get? .x5 = some lo := by
        simp [staged, hiState, loState, loaded, read_put, read_put_other]
      change (rX_bits (.Regidx 5#5)).run (staged base copyStoreLo hiState) =
        .ok lo (staged base copyStoreLo hiState)
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read (staged base copyStoreLo hiState) .x5 lo reg]
    · exact read_put _ _ _
  have hiStore : Replay base storeLo 1 (copyState base s physicalLo physicalHi lo hi) := by
    refine one_fallthrough (site := copyStoreHi)
      (List.getElem_mem (l := sites) (n := 37) (by decide)) ready.liveWriteHi ?_ ?_
    · apply store_effect _ (.Regidx 6) (.Regidx 18) 8 hi _ _ ready.writeHi
      have reg : (staged base copyStoreHi storeLo).regs.get? .x6 = some hi := by
        simp [staged, storeLo, stored, wordRegs, hiState, loaded, read_put, read_put_other]
      change (rX_bits (.Regidx 6#5)).run (staged base copyStoreHi storeLo) =
        .ok hi (staged base copyStoreHi storeLo)
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read (staged base copyStoreHi storeLo) .x6 hi reg]
    · exact read_put _ _ _
  exact Replay.append loLoad (Replay.append hiLoad (Replay.append loStore hiStore))

end Quic.HpMask.RISCV64

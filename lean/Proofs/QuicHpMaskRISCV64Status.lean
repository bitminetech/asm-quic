import Expected.QuicHpMaskRISCV64Status
import Proofs.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem statusMember : statusSite ∈ sites := by
  exact List.getElem_mem (l := sites) (n := 33) (by decide)

theorem status_branch : StatusExpected := by
  intro base s status atPC atStatus misa landingPads fetched aligned
  let pre := put s .nextPC (base + 78#64)
  let next := if status = 0#64 then base + 78#64 else base + 90#64
  let post := if status = 0#64 then pre else put pre .nextPC (base + 90#64)
  have compressed := zca_enabled s misa
  have dc := decoded s compressed landingPads statusSite statusMember
  have prePC : pre.regs.get? .PC = some (base + 76#64) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have preStatus : pre.regs.get? .x10 = some status :=
    (read_put_other _ _ _ _ (by decide)).trans atStatus
  have readStatus : (rX_bits (.Regidx 10#5)).run pre = .ok status pre := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre .x10 status preStatus]
  have zeroRead : (rX_bits (.Regidx 0#5)).run pre = .ok 0#64 pre := rfl
  have permit := permit_jump pre (base + 90#64) aligned (zca_after_nextPC s (base + 78#64) misa)
  have result : (execute statusSite.instr).run pre = .ok (.Retire_Success ()) post := by
    change (execute_BTYPE 14 (.Regidx 0) (.Regidx 10) .BNE).run pre = _
    simp only [execute_BTYPE, run_bind]
    erw [readStatus]
    simp only
    erw [zeroRead]
    simp only [run_pure]
    by_cases success : status = 0#64
    · simp [success, post, RETIRE_SUCCESS]
    · have target : base + 76#64 + sign_extend (m := 64) (14 : BitVec 13) = base + 90#64 := by
        simp [BitVec.add_assoc]; rfl
      have nonzero : (status == 0#64) = false := by simpa using success
      simp only [bne, nonzero, Bool.not_false, if_true, run_bind]
      erw [run_read pre .PC _ prePC]
      simp only

      erw [target, permit]
      simp [post, success]
  have atNext : post.regs.get? .nextPC = some next := by
    by_cases success : status = 0#64 <;> simp [post, pre, next, success, read_put]
  have retired : (retireDecoded execute statusSite.encoding.width statusSite.instr).run s =
      .ok true (put post .PC next) := by
    have getPC : (get_arch_pc ()).run s = .ok (base + 76#64) s := run_read _ _ _ atPC
    have fall : base + 76#64 + BitVec.ofNat 64 statusSite.encoding.width = base + 78#64 := by
      simp [statusSite, Encoding.width, BitVec.add_assoc]
    simp only [retireDecoded, run_bind, getPC, fall, run_next_pc, ← show pre = put s .nextPC (base + 78#64) from rfl,
      result, run_tick _ _ atNext, run_pure]
  have stateEq : put post .PC next = branchState base s status := by
    by_cases success : status = 0#64 <;> simp [branchState, post, pre, next, success]
  rw [stateEq] at retired
  exact Replay.step statusMember atPC fetched dc retired (Replay.done _)

end Quic.HpMask.RISCV64

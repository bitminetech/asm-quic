import Expected.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicSetLossTimerRFCRISCV64Commit
import Proofs.QuicSetLossTimerRFCRISCV64CommitAddress
import Proofs.QuicSetLossTimerRFCRISCV64Status

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Event Word)

theorem Fetched.append {base : Word} {s t u : RAMMachine} {a b : List Event}
    (first : Fetched base s a t) (second : Fetched base t b u) :
    Fetched base s (a ++ b) u := by
  induction first with
  | done => exact second
  | next obs step other _ ih => exact .next obs step other (ih second)

theorem commit_block_equal : CommitBlockExpected := by
  intro mapping base conn value physical s addressed written stage atPC atConn atValue
    aligned zca0 zca1 zca2 zic0 zic1 fetch0 fetch1 fetch2 ram alignment
  obtain ⟨_, first, rfl⟩ := commit_address_equal mapping base conn s atPC atConn
    (aligned 0) zca0 zic0 fetch0
  have addressedPC : addressed.regs.get? .PC = some (base + 328) := read_put _ _ _
  have addressedPtr : addressed.regs.get? .x31 = some (conn + 2047) :=
    (read_put_other _ _ _ _ (by decide : Register.x31 ≠ .PC)).trans (read_put _ _ _)
  have stageVal : stage.regs.get? .x19 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x19 ≠ .PC)).trans
        ((read_put_other _ _ _ _ (by decide : Register.x19 ≠ .x31)).trans
          ((read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC)).trans atValue)))
  have source : (rX_bits (.Regidx 19)).run stage = .ok value stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x19 _ stageVal
  obtain ⟨_, second, rfl⟩ := commit_equal mapping base conn value physical addressed
    addressedPC addressedPtr source (aligned 1) zca1 zic1 fetch1 ram alignment
  have writtenPC : written.regs.get? .PC = some (base + 332) := read_put _ _ _
  obtain ⟨_, third, rfl⟩ := status_equal mapping base written writtenPC (aligned 2) zca2 fetch2
  exact first.append (second.append third)

end Quic.SetLossTimer.RFC9002.RISCV64

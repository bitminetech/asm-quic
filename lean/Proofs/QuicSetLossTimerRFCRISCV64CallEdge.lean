import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CallEdge
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem callIndex (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have bounds := i.isLt
  simp only [Fin.ext_iff]
  omega

private def jalImmediate (i : Fin 4) : BitVec 21 :=
  [-5036, -5154, -4800, -4898][i.val]'(by exact i.isLt)

theorem call_edge_equal : CallEdgeExpected := by
  intro mapping base s i off pc continuation target stage atPC aligned targetAligned
    feature stageFeature noLanding grant
  let after := put (put stage .nextPC target) .x1 continuation
  let t := put after .PC target
  let instr := instruction.JAL (jalImmediate i, .Regidx 1)
  have stagePC : stage.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  have readNext : (get_next_pc ()).run stage = .ok continuation stage :=
    run_read stage .nextPC continuation (read_put _ _ _)
  have resolved : pc + sign_extend (m := 64) (jalImmediate i) = target := by
    unfold pc target off
    rw [BitVec.add_assoc]
    congr 1
    rcases callIndex i with eq | eq | eq | eq <;> subst i <;> decide
  have effect : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    change (execute_JAL (jalImmediate i) (.Regidx 1)).run stage = _
    simp only [execute_JAL, run_bind, run_pure, readNext, run_read stage .PC pc stagePC, resolved,
      permit_jump stage _ targetAligned stageFeature]
    rfl
  have nextPC : after.regs.get? .nextPC = some target :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x1)).trans (read_put _ _ _)
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2)) atPC aligned feature
    (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword off) ≠ true := by
    rcases callIndex i with eq | eq | eq | eq <;> subst i <;> decide
  rw [if_neg ordinary] at fetched
  have decoded : (encdec_backwards (halfword (off + 2) ++ halfword off)).run s = .ok instr s := by
    unfold instr off
    rcases callIndex i with eq | eq | eq | eq <;> subst i <;>
      unfold encdec_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled,
        noLanding, ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = off :=
      Quic.CloseTimer.RISCV64.delta base off (by
        rcases callIndex i with eq | eq | eq | eq <;> subst i <;> decide)
    simp only [bind, Option.bind, delta]
    rcases callIndex i with eq | eq | eq | eq <;> subst i <;> rfl
  exact ⟨t, .next obs (retire_base execute _ instr pc target atPC fetched decoded effect nextPC)
    (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64

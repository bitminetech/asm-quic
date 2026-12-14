import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64ScratchStore
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister run_store_word wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem scratchIndex (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h := i.isLt
  simp only [Fin.ext_iff]
  omega

theorem scratch_store_equal : ScratchStoreExpected := by
  intro mapping base sp value phy s i pc next stage atPC atSP source aligned feature grab ram align
  let after := patchWord stage phy value
  let t := put after .PC next
  let inst := instruction.C_SDSP (6, .Regidx 11)
  have nextAdd : pc + 2#64 = next := by
    unfold pc next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have stageSP : stage.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atSP
  have pointer : (rX_bits (.Regidx 2)).run stage = .ok sp stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x2 sp stageSP
  have effect : (execute inst).run stage = .ok (.Retire_Success ()) after := by
    change (execute_STORE 48 (.Regidx 11) (.Regidx 2) 8).run stage = _
    exact run_store_word _ 48 ram align _ pointer rfl source
  have nextPC : after.regs.get? .nextPC = some next :=
    (congrArg (·.get? .nextPC) (wordRegs stage phy value)).trans (read_put _ _ _)
  have compressed : isRVC (halfword (scratchSite i)) = true := by rcases scratchIndex i with a | a | a | a <;> subst i <;> decide
  have fetch := fetch_from_mapping pc (halfword (scratchSite i)) (halfword (scratchSite i + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grab)
  rw [if_pos compressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword (scratchSite i))).run s = .ok inst s := by
    unfold inst
    rcases scratchIndex i with a | a | a | a <;> subst i <;> unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        feature, ↓reduceIte] <;> rfl
  have event : observe base s = some (pc, none, some (sp + 48, 8)) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = scratchSite i :=
      Quic.CloseTimer.RISCV64.delta base (scratchSite i) (by rcases scratchIndex i with a | a | a | a <;> subst i <;> decide)
    simp only [bind, Option.bind, delta]
    rcases scratchIndex i with a | a | a | a <;> subst i <;> simp [scratchSite, atSP] <;> rfl
  have retired := retire_compressed (after := after) execute _ inst pc next atPC fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired effect nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64

import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Stack
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister add_immediate run_store_word wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem first_step_equal : FirstStepExpected := by
  intro mapping base stack s pc sp aligned feature grant
  let next := base + 2
  let stage := put s .nextPC next
  let after := put stage .x2 (stack - 64)
  let t := put after .PC next
  have atSP : stage.regs.get? .x2 = some stack :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans sp
  have readSP : (rX_bits (.Regidx 2)).run stage = .ok stack stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x2 stack atSP
  have exec : (execute (.C_ADDI16SP (-4))).run stage = .ok (.Retire_Success ()) after := by
    change (execute_ITYPE (-64) (.Regidx 2) (.Regidx 2) .ADDI).run stage = _
    apply add_immediate (-64) _ _ stack readSP
    have allocated : stack + (-64 : Word) = stack - 64 := by bv_omega
    change EStateM.Result.ok () (put stage .x2 (stack + (-64 : Word))) = _
    rw [allocated]
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping base (halfword 0) (halfword 2) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have isCompressed : isRVC (halfword 0) = true := by decide
  rw [if_pos isCompressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword 0)).run s = .ok (.C_ADDI16SP (-4)) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, feature, ↓reduceIte]
    rfl
  have event : observe base s = some (base, none, none) := by
    unfold observe
    rw [pc]
    simp only [bind, Option.bind, BitVec.sub_self, BitVec.toNat_zero]
    rfl
  exact ⟨t, .next event (retire_compressed execute _ _ base next pc fetch decoded exec nextPC) (by keepRegisters) (.done t), rfl⟩

private theorem saveIndex (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have bounds := i.isLt
  simp only [Fin.ext_iff]
  omega

theorem stack_store_equal : StackStoreExpected := by
  intro mapping base sp value phy s i pc next stage atPC atSP source aligned feature grab ram align
  let after := patchWord stage phy value
  let t := put after .PC next
  let inst := instruction.C_SDSP (BitVec.ofNat 6 i.val, .Regidx (savedRegister i))
  have nextAdd : pc + 2#64 = next := by
    unfold pc next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have stageSP : stage.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atSP
  have pointer : (rX_bits (.Regidx 2)).run stage = .ok sp stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x2 sp stageSP
  have effect : (execute inst).run stage = .ok (.Retire_Success ()) after := by
    have store (k : Fin 5) :
        execute (.C_SDSP (BitVec.ofNat 6 k.val, .Regidx (savedRegister k))) =
          execute_STORE (BitVec.ofNat 12 (8*k.val)) (.Regidx (savedRegister k)) (.Regidx 2) 8 := by
      rcases saveIndex k with eq | eq | eq | eq | eq <;> subst k <;> rfl
    unfold inst
    rw [store]
    apply run_store_word _ _ ram align _ pointer _ source
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;> rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (congrArg (·.get? .nextPC) (wordRegs stage phy value)).trans (read_put _ _ _)
  have compressed : isRVC (halfword (saveOffset i)) = true := by
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;> decide
  have fetch := fetch_from_mapping pc (halfword (saveOffset i)) (halfword (saveOffset i + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grab)
  rw [if_pos compressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword (saveOffset i))).run s = .ok inst s := by
    unfold inst
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;>
      unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        feature, ↓reduceIte] <;> rfl
  have event : observe base s = some (pc, none, some (stackSlot sp i, 8)) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = saveOffset i :=
      Quic.CloseTimer.RISCV64.delta base (saveOffset i) (by have h := i.isLt; unfold saveOffset; omega)
    simp only [bind, Option.bind, delta]
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;> simp [saveOffset, stackSlot, atSP] <;> rfl
  have retired := retire_compressed (after := after) execute _ inst pc next atPC fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired effect nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64

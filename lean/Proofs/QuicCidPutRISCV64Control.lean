import Proofs.QuicCidPutRISCV64Step

noncomputable section
set_option maxHeartbeats 1600000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Copy (address)
open Quic.Copy.RISCV64 (scalar branchResult)
open Quic.Put24.Contract (Load)

private theorem plain {l : Load .linuxRV} {s : Input} {now : RAMMachine}
    (off : Nat) (bound : off < 2^64) {inst : instruction}
    (ordinary : (match inst with | .LOAD _ | .STORE _ => false | _ => true) = true) :
    observe (key l s) (address l.actualEntry off) inst now = some (event (key l s) off) := by
  unfold observe
  rw [show (address l.actualEntry off - (key l s).entry).toNat = off from offsetAt _ _ bound]
  cases inst <;> simp_all [event, key]

theorem advance {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now) (off : Nat) (r : Register) (v : Address)
    (choice : (off = 16 ∧ r = .x12) ∨ (off = 28 ∧ r = .x10) ∨
      (off = 30 ∧ r = .x12) ∨ (off = 32 ∧ r = .x13))
    (isWord : RegisterType r = Address)
    (atPC : now.regs.get? .PC = some (address l.actualEntry off))
    (found : now.regs.get? r = some (isWord.symm ▸ v)) :
    Executes (key l s) [event (key l s) off] now
      (setRegPC now (address l.actualEntry (off + 2)) r
        (isWord.symm ▸ (v + if off = 16 then 8 else if off = 32 then -1 else 1))) := by
  rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let staged := put now .nextPC (address l.actualEntry 18)
    have val : staged.regs.get? .x12 = some v :=
      (read_put_other now .nextPC .x12 _ (by decide)).trans found
    have rx : (rX_bits (.Regidx 12)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ val]
    have ran : (execute_ITYPE (8) (.Regidx 12) (.Regidx 12) .ADDI).run staged =
        .ok (.Retire_Success ()) (put staged .x12 (v + (8))) := by
      simp only [execute_ITYPE, run_bind, run_pure, rx]
      rfl
    exact executeAt h stable atPC (by decide) rfl ran
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (plain _ (by decide) rfl)
  · let staged := put now .nextPC (address l.actualEntry 30)
    have val : staged.regs.get? .x10 = some v :=
      (read_put_other now .nextPC .x10 _ (by decide)).trans found
    have rx : (rX_bits (.Regidx 10)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ val]
    have ran : (execute_ITYPE (1) (.Regidx 10) (.Regidx 10) .ADDI).run staged =
        .ok (.Retire_Success ()) (put staged .x10 (v + (1))) := by
      simp only [execute_ITYPE, run_bind, run_pure, rx]
      rfl
    exact executeAt h stable atPC (by decide) rfl ran
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (plain _ (by decide) rfl)
  · let staged := put now .nextPC (address l.actualEntry 32)
    have val : staged.regs.get? .x12 = some v :=
      (read_put_other now .nextPC .x12 _ (by decide)).trans found
    have rx : (rX_bits (.Regidx 12)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ val]
    have ran : (execute_ITYPE (1) (.Regidx 12) (.Regidx 12) .ADDI).run staged =
        .ok (.Retire_Success ()) (put staged .x12 (v + (1))) := by
      simp only [execute_ITYPE, run_bind, run_pure, rx]
      rfl
    exact executeAt h stable atPC (by decide) rfl ran
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (plain _ (by decide) rfl)
  · let staged := put now .nextPC (address l.actualEntry 34)
    have val : staged.regs.get? .x13 = some v :=
      (read_put_other now .nextPC .x13 _ (by decide)).trans found
    have rx : (rX_bits (.Regidx 13)).run staged = .ok v staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ val]
    have ran : (execute_ITYPE (-1) (.Regidx 13) (.Regidx 13) .ADDI).run staged =
        .ok (.Retire_Success ()) (put staged .x13 (v + (-1))) := by
      simp only [execute_ITYPE, run_bind, run_pure, rx]
      rfl
    exact executeAt h stable atPC (by decide) rfl ran
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (plain _ (by decide) rfl)
theorem guard {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now) (count : Address)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 18))
    (atCount : now.regs.get? .x13 = some count) :
    Executes (key l s) [event (key l s) 18] now
      (setPCs now (address l.actualEntry (if count = 0 then 36 else 20))) := by
  let staged := put now .nextPC (address l.actualEntry 20)
  have stagedStable : Stable s staged := stablePut stable .nextPC _ (by decide)
  have value : staged.regs.get? .x13 = some count := (read_put_other _ _ _ _ (by decide)).trans atCount
  have r13 : (rX_bits (.Regidx 13)).run staged = .ok count staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 count value]
  have r0 : (rX_bits (.Regidx 0)).run staged = .ok 0 staged := rfl
  have stagedPC : staged.regs.get? .PC = some (address l.actualEntry 18) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have runPC : (readReg .PC).run staged = .ok (address l.actualEntry 18) staged :=
    run_read _ _ _ stagedPC
  have permit : (jump_to (address l.actualEntry 36)).run staged =
      .ok (.Retire_Success ()) (put staged .nextPC (address l.actualEntry 36)) :=
    permit_jump staged _ (evenAt h 36 (by decide)) (h.compressed staged stagedStable)
  by_cases zero : count = 0
  · rw [if_pos zero]
    have effect : (execute_BTYPE 18 (.Regidx 0) (.Regidx 13) .BEQ).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (address l.actualEntry 36)) := by
      simp only [execute_BTYPE, run_bind, r13, r0, run_pure, zero, beq_self_eq_true, if_true, runPC]
      change (jump_to (address l.actualEntry 18 + 18#64)).run staged = _
      rw [addressPC l.actualEntry 18 18]
      exact permit
    have same : put staged .nextPC (address l.actualEntry 36) =
        put now .nextPC (address l.actualEntry 36) := stagedOverwrite _ _ _
    rw [same] at effect
    exact executeAt h stable atPC (by decide) rfl effect (read_put _ _ _) (plain _ (by decide) rfl)
  · rw [if_neg zero]
    have effect : (execute_BTYPE 18 (.Regidx 0) (.Regidx 13) .BEQ).run staged =
        .ok (.Retire_Success ()) staged := by
      simp only [execute_BTYPE, run_bind, r13, r0, run_pure, beq_iff_eq, zero, if_false]
      rfl
    exact executeAt h stable atPC (by decide) rfl effect (read_put _ _ _) (plain _ (by decide) rfl)

theorem back {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 34)) :
    Executes (key l s) [event (key l s) 34] now (setPCs now (address l.actualEntry 18)) := by
  let staged := put now .nextPC (address l.actualEntry 36)
  have stable' : Stable s staged := stablePut stable .nextPC _ (by decide)
  have target : address l.actualEntry 34 - 16#64 = address l.actualEntry 18 := by
    unfold address
    bv_omega
  have effect := run_jump_back_16 staged _ _ ((read_put_other _ _ _ _ (by decide)).trans atPC)
    (read_put _ _ _) (by rw [target]; exact evenAt h 18 (by decide)) (h.compressed staged stable')
  rw [target, show put staged .nextPC (address l.actualEntry 18) = _ from stagedOverwrite _ _ _] at effect
  exact executeAt h stable atPC (by decide) rfl effect (read_put _ _ _) (plain _ (by decide) rfl)

theorem success {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 36)) :
    Executes (key l s) [event (key l s) 36] now (setRegPC now (address l.actualEntry 38) .x10 0) :=
  executeAt h stable atPC (by decide) rfl rfl
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (plain _ (by decide) rfl)

theorem resume {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 38)) :
    Executes (key l s) [event (key l s) 38] now (setPCs now (Contract.continuation l)) := by
  let staged := put now .nextPC (address l.actualEntry 40)
  have stable' : Stable s staged := stablePut stable .nextPC _ (by decide)
  have link := (stable'.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans h.link
  have effect := run_link_return staged _ _ link (read_put _ _ _) h.linkEven
    (h.compressed staged stable') (h.landingPadsDisabled staged stable')
  rw [show put staged .nextPC (Contract.continuation l) = _ from stagedOverwrite _ _ _] at effect
  exact executeAt h stable atPC (by decide) rfl effect (read_put _ _ _) (plain _ (by decide) rfl)

end Quic.CidPut.RISCV64

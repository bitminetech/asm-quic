import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntGetRISCV64Trace

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem liveEqual {s : Guest} {m n : RAMMachine} (eq : m.mem = n.mem) :
    liveByte s m = liveByte s n := by unfold liveByte; rw [eq]

theorem finish {l s m i f} (h : Loaded l s) (a : Located l s m i f)
    (short : i = 236 ∨ i = 228 ∨ i = 216) :
    ∃ t, Executes (finishTrace (key l s) i) m t ∧
      t.regs.get? .PC = some (callReturn l) ∧ t.regs.get? .nextPC = some (callReturn l) ∧
      ResidentFrame s.footprint s.machine t ∧ (reg t .x10).toNat = (if i = 236 then 1 else 0) ∧
      t.mem = m.mem ∧ {t with regs := m.regs, mem := m.mem} = m := by
  rcases short with rfl | rfl | rfl
  · obtain ⟨u, run, loc, eq, ctrl⟩ := (a.add h .x10 none 1 .i236 (by decide)).finished
    refine ⟨setPCs u (callReturn l), run.append (stepReturn h (.inr (.inr rfl)) loc.frame loc.pc),
      atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      resident_trans loc.frame (frameSetPCs _ _ _), ?_, eq, overrideControl ctrl (by cases u <;> rfl)⟩
    have atm := (loc.regs.setPCs (callReturn l)) .x10
    change (setPCs u (callReturn l)).regs.get? .x10 = some (0#64 + sign_extend (m := 64) (1#12)) at atm
    rw [reg, atm]
    decide
  · obtain ⟨u, run, loc, eq, ctrl⟩ := (a.add h .x10 none 0 .i228 (by decide)).finished
    refine ⟨setPCs u (callReturn l), run.append (stepReturn h (.inr (.inl rfl)) loc.frame loc.pc),
      atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      resident_trans loc.frame (frameSetPCs _ _ _), ?_, eq, overrideControl ctrl (by cases u <;> rfl)⟩
    have atm := (loc.regs.setPCs (callReturn l)) .x10
    change (setPCs u (callReturn l)).regs.get? .x10 = some (0#64 + sign_extend (m := 64) (0#12)) at atm
    rw [reg, atm]
    decide
  · obtain ⟨u, run, loc, eq, ctrl⟩ := (a.add h .x10 none 0 .i216 (by decide)).finished
    refine ⟨setPCs u (callReturn l), run.append (stepReturn h (.inl rfl) loc.frame loc.pc),
      atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      resident_trans loc.frame (frameSetPCs _ _ _), ?_, eq, overrideControl ctrl (by cases u <;> rfl)⟩
    have atm := (loc.regs.setPCs (callReturn l)) .x10
    change (setPCs u (callReturn l)).regs.get? .x10 = some (0#64 + sign_extend (m := 64) (0#12)) at atm
    rw [reg, atm]
    decide

end Quic.DerIntGet.RISCV64

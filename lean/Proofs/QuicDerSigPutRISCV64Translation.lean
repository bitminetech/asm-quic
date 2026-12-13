import Proofs.QuicDerSigPutRISCV64State

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

private theorem absentRead {s : RAMMachine} {q : Register} (none : s.regs.get? q = Option.none) :
    ∃ err, (LeanRV64D.readReg q).run s = .error err s := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind, show (get : SailM RAMMachine).run s = .ok s s from rfl]
  simp only [none]
  exact ⟨_, rfl⟩

/-- Translation mode inspects only mstatus and satp, with no RAM access. -/
theorem translationTransfer {t u : RAMMachine} {bits : Address} {mode : SATPMode}
    (mstatus : t.regs.get? .mstatus = some bits)
    (mstatus' : u.regs.get? .mstatus = some bits)
    (satp : t.regs.get? .satp = u.regs.get? .satp)
    (success : (translationMode .User).run t = .ok mode t) :
    (translationMode .User).run u = .ok mode u := by
  have m := run_read t .mstatus bits mstatus
  have m' := run_read u .mstatus bits mstatus'
  unfold translationMode at success ⊢
  have user : (Privilege.User == .Machine) = false := by decide
  simp only [user, Bool.false_eq_true, if_false, architecture, ↓run_bind, ↓run_pure, m, m'] at success ⊢
  have e : _get_Mstatus_SXL bits = 0#2 ∨ _get_Mstatus_SXL bits = 1#2 ∨
      _get_Mstatus_SXL bits = 2#2 ∨ _get_Mstatus_SXL bits = 3#2 := by bv_omega
  rcases e with e | e | e | e
  · rw [e] at success
    cases success
  · rw [e] at success ⊢
    simp only [architecture_bits_backwards, run_pure, run_bind] at success ⊢
    cases rt : t.regs.get? .satp with
    | none =>
      obtain ⟨_, fail⟩ := absentRead rt
      rw [fail] at success
      cases success
    | some val =>
      have r' := satp.symm.trans rt
      rw [run_read _ _ _ rt] at success
      rw [run_read _ _ _ r']
      simp only [] at success ⊢
      cases hm : satpMode_of_bits .RV32 (0#3 +++ _get_Satp32_Mode (Mk_Satp32 (Sail.BitVec.extractLsb val 31 0))) with
      | none => rw [hm] at success; cases success
      | some value => rw [hm] at success; cases success; rfl
  · rw [e] at success ⊢
    simp only [architecture_bits_backwards, run_pure, run_bind] at success ⊢
    have check (s : RAMMachine) : (LeanRV64D.assert (Functions.xlen ≥b 64)
        "sys/vmem.sail:255.25-255.26").run s = .ok () s := rfl
    simp only [check] at success ⊢
    cases rt : t.regs.get? .satp with
    | none =>
      obtain ⟨_, fail⟩ := absentRead rt
      rw [fail] at success
      cases success
    | some val =>
      have r' := satp.symm.trans rt
      rw [run_read _ _ _ rt] at success
      rw [run_read _ _ _ r']
      simp only [] at success ⊢
      cases hm : satpMode_of_bits .RV64 (_get_Satp64_Mode (Mk_Satp64 val)) with
      | none => rw [hm] at success; cases success
      | some value => rw [hm] at success; cases success; rfl
  · rw [e] at success
    cases success

end Quic.DerSigPut.RISCV64

import Expected.QuicSetLossTimerRFCRISCV64CreditSteps
import Proofs.QuicSetLossTimerRFCRISCV64CreditBranch
import Proofs.QuicSetLossTimerRFCRISCV64CreditRead

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

private theorem nextAddress (base : Word) (off : Nat) :
    atOffset base off + 4 = atOffset base (off + 4) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem credit_steps_equal : CreditStepsExpected := by
  constructor
  · intro mapping base pointer status mode s i pc source grant
    let spec := creditReadSite i
    have step := credit_read_equal mapping base pointer s i status mode
    change s.regs.get? .PC = some (atOffset base spec.site) →
      creditReadPointer spec s = some pointer → _ at step
    have width : spec.width = 4 := by
      have bound := i.isLt
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        simp only [Fin.ext_iff]; omega
      rcases h with h | h | h | h | h | h <;> subst i <;> rfl
    have step := step pc source grant.fetch.aligned grant.fetch.compressed grant.noLanding grant.fetch.fetched
    rw [width] at step
    have next : base + BitVec.ofNat 64 spec.site + BitVec.ofNat 64 4 = atOffset base (spec.site + 4) :=
      nextAddress base spec.site
    rw [next] at step
    obtain ⟨_, run, rfl⟩ := step grant.effective grant.mstatus grant.unprivileged grant.user
      grant.translated grant.ram grant.aligned
    exact run
  · intro mapping base lhs rhs s i pc left right grant
    let spec := creditBranchSite i
    have step := credit_branch_equal mapping base lhs rhs s i
    have next : base + BitVec.ofNat 64 spec.site + 4 = atOffset base (spec.site + 4) :=
      nextAddress base spec.site
    change _ → (rX_bits (.Regidx spec.left)).run
      (put s .nextPC (base + BitVec.ofNat 64 spec.site + 4)) = _ → _ at step
    rw [next] at step
    obtain ⟨_, run, rfl⟩ := step pc left right grant.site.aligned grant.destination
      grant.site.compressed grant.stageCompressed grant.noLanding grant.site.fetched
    cases h : takeBranch spec.kind lhs rhs <;> simpa [branchAt, setPC, stageAt, h, spec, atOffset] using run

end Quic.SetLossTimer.RFC9002.RISCV64

import Expected.QuicSetLossTimerRFCRISCV64CreditBranch
import Expected.QuicSetLossTimerRFCRISCV64CreditRead
import Expected.QuicSetLossTimerRFCRISCV64LossGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def runCreditRead (mapping : LinuxMapping) (base pointer status : Word)
    (mode : SATPMode) (s : RAMMachine) (i : Fin 6) : Prop :=
  let spec := creditReadSite i
  let address := pointer + BitVec.ofNat 64 spec.displacement
  s.regs.get? .PC = some (atOffset base spec.site) →
  creditReadPointer spec s = some pointer →
  ReadGrant mapping base s spec.site (spec.site + 4) address status mode →
  Fetched base s [(atOffset base spec.site, some (address, 8), none)]
    (registerAt s base (spec.site + 4) .x5 (mappedBytes mapping address 8))

def runCreditBranch (mapping : LinuxMapping) (base lhs rhs : Word)
    (s : RAMMachine) (i : Fin 7) : Prop :=
  let spec := creditBranchSite i
  let stage := stageAt s base (spec.site + 4)
  s.regs.get? .PC = some (atOffset base spec.site) →
  (rX_bits (.Regidx spec.left)).run stage = .ok lhs stage →
  (rX_bits (.Regidx spec.right)).run stage = .ok rhs stage →
  BranchGrant mapping base s spec.site spec.target →
  Fetched base s [(atOffset base spec.site, none, none)]
    (branchAt s base (spec.site + 4) spec.target (takeBranch spec.kind lhs rhs))

def CreditStepsExpected : Prop :=
  (∀ mapping base pointer status mode s i, runCreditRead mapping base pointer status mode s i) ∧
    (∀ mapping base lhs rhs s i, runCreditBranch mapping base lhs rhs s i)

end Quic.SetLossTimer.RFC9002.RISCV64

import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Branch
import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled executeBranch branchCond)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem branchIndex (i : Fin 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
  have bound := i.isLt
  simp only [Fin.ext_iff]
  omega

private def immediate (site : BranchSite) : BitVec 13 :=
  BitVec.ofNat 13 site.target - BitVec.ofNat 13 site.site

theorem branch_equal : BranchExpected := by
  intro mapping base lhs rhs s i site pc target fallthrough stage take next atPC left right
    aligned targetAligned feature stageFeature noLanding grant
  let instr := instruction.BTYPE (immediate site, .Regidx site.right, .Regidx site.left, site.kind)
  let after := if take then put stage .nextPC target else stage
  let t := put after .PC next
  have stagePC : stage.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  have resolved : pc + sign_extend (m := 64) (immediate site) = target := by
    unfold pc target
    rw [BitVec.add_assoc]
    congr 1
    rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> decide
  have supported : site.kind = .BGEU ∨ site.kind = .BLTU ∨ site.kind = .BEQ ∨ site.kind = .BNE := by
    rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> first | exact Or.inl rfl | exact Or.inr (.inl rfl) | exact Or.inr (.inr (.inl rfl)) | exact Or.inr (.inr (.inr rfl))
  have decision : branchCond lhs rhs site.kind = take := by
    unfold take takeBranch
    cases site.kind <;> rfl
  have effect : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    change (execute_BTYPE (immediate site) (.Regidx site.right) (.Regidx site.left) site.kind).run
      stage = _
    have execution := executeBranch stage pc (immediate site) (.Regidx site.left) (.Regidx site.right)
      lhs rhs stagePC left right (resolved.symm ▸ targetAligned) stageFeature site.kind supported
    rwa [resolved, decision] at execution
  have atNext : after.regs.get? .nextPC = some next := by
    unfold after next
    split <;> exact read_put _ _ _
  have fetched := fetch_from_mapping pc (halfword site.site) (halfword (site.site + 2))
    atPC aligned feature (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword site.site) ≠ true := by
    rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> decide
  rw [if_neg ordinary] at fetched
  have decoded : (encdec_backwards (halfword (site.site + 2) ++ halfword site.site)).run s =
      .ok instr s := by
    unfold instr site
    rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> unfold encdec_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        pauseEnabled, noLanding, ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = site.site := Quic.CloseTimer.RISCV64.delta base site.site (by
      rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
        subst i <;> decide)
    simp only [bind, Option.bind, delta]
    rcases branchIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;>
      subst i <;> rfl
  exact ⟨t, .next obs (retire_base execute _ instr pc next atPC fetched decoded effect atNext)
    (by first | (apply Unchanged.putReg (by decide); unfold after; split <;> keepRegisters) | keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64

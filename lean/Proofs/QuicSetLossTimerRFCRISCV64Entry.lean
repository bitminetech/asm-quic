import Expected.QuicSetLossTimerRFCRISCV64Entry
import Proofs.QuicSetLossTimerRFCRISCV64Stack
import Proofs.QuicSetLossTimerRFCRISCV64Setup
import Proofs.QuicSetLossTimerRFCRISCV64ClockSave
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem entryPC (base sp : Word) (s : RAMMachine) (values physical : Nat → Word) (i : Nat) :
    (entrySaved base sp s values physical i).regs.get? .PC = some (atOffset base (2 + 2 * i)) := by
  cases i <;> exact read_put _ _ _

private theorem entryPreserved (base sp : Word) (s : RAMMachine) (values physical : Nat → Word)
    (i : Nat) (r : Register) (pc : r ≠ .PC) (nextPC : r ≠ .nextPC) :
    (entrySaved base sp s values physical i).regs.get? r = (registerAt s base 2 .x2 sp).regs.get? r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [entrySaved, setPC, stageAt, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ nextPC,
      wordRegs, ih]

theorem entry_equal : EntryExpected := by
  intro mapping base stack conn clock clockPhysical s values physical sp saved connected clockSaved initialized ready
    atPC atSP atConn atClock allocateGrant spillGrant connectionGrant clockGrant writeClock alignedClock
    minimumGrant indexGrant
  have atZero : atOffset base 0 = base := by simp [atOffset]
  have alignment : Sail.BitVec.access base 0 = 0#1 := atZero ▸ allocateGrant.aligned
  have fetchedEntry : InitialFetchGranules mapping s base (halfword 0) (halfword 2) :=
    atZero ▸ allocateGrant.fetched
  obtain ⟨_, allocated, rfl⟩ := first_step_equal mapping base stack s atPC atSP alignment
    allocateGrant.compressed fetchedEntry
  have spill (i : Fin 5) : Fetched base (entrySaved base sp s values physical i.val)
      [(atOffset base (saveOffset i), none, some (stackSlot sp i, 8))]
      (entrySaved base sp s values physical (i.val + 1)) := by
    let before := entrySaved base sp s values physical i.val
    have spAt : before.regs.get? .x2 = some sp := by
      rw [entryPreserved base sp s values physical i.val .x2 (by decide) (by decide)]
      simp (disch := decide) only [registerAt, stageAt, setPC, read_put_other, read_put]
    obtain ⟨grant, value, ram, alignment⟩ := spillGrant i
    obtain ⟨_, trace, rfl⟩ := stack_store_equal mapping base sp (values i.val) (physical i.val) before i
      (entryPC base sp s values physical i.val) spAt value grant.aligned grant.compressed grant.fetched ram alignment
    have nextEq : saveOffset i + 2 = 2 + 2 * (i.val + 1) := by unfold saveOffset; omega
    simpa only [entrySaved, atOffset, stageAt, setPC, nextEq] using trace
  have savedTrace := allocated.append ((spill 0).append ((spill 1).append
    ((spill 2).append ((spill 3).append (spill 4)))))
  have connectRun : Fetched base saved [(atOffset base 12, none, none)] connected := by
    have connAt : saved.regs.get? .x10 = some conn := by
      rw [entryPreserved base sp s values physical 5 .x10 (by decide) (by decide)]
      simp (disch := decide) only [registerAt, stageAt, setPC, read_put_other, atConn]
    obtain ⟨_, trace, rfl⟩ := init_equal mapping base conn saved 0
      (entryPC base sp s values physical 5) (fun _ => connAt) connectionGrant.aligned
      connectionGrant.compressed connectionGrant.fetched
    exact trace
  have clockRun : Fetched base connected [(atOffset base 14, none, some (sp + 40, 8))] clockSaved := by
    have atStage : (stageAt connected base 16).regs.get? .x11 = some clock := by
      simp (disch := decide) only [connected, registerAt, stageAt, setPC, read_put_other]
      rw [entryPreserved base sp s values physical 5 .x11 (by decide) (by decide)]
      simp (disch := decide) only [registerAt, stageAt, setPC, read_put_other, atClock]
    have src : (rX_bits (.Regidx 11)).run (stageAt connected base 16) =
        .ok clock (stageAt connected base 16) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x11 _ atStage
    have spAt : connected.regs.get? .x2 = some sp := by
      simp (disch := decide) only [connected, registerAt, stageAt, setPC, read_put_other]
      rw [entryPreserved base sp s values physical 5 .x2 (by decide) (by decide)]
      simp (disch := decide) only [registerAt, stageAt, setPC, read_put_other, read_put]
    obtain ⟨_, trace, rfl⟩ := clock_save_equal mapping base sp clock clockPhysical connected
      (read_put _ _ _) spAt src clockGrant.aligned clockGrant.compressed clockGrant.fetched writeClock alignedClock
    exact trace
  have minimumRun : Fetched base clockSaved [(atOffset base 16, none, none)] initialized := by
    obtain ⟨_, trace, rfl⟩ := init_equal mapping base conn clockSaved 1
      (read_put _ _ _) (fun h => (by decide : (1 : Fin 3) ≠ 0) h |>.elim)
      minimumGrant.aligned minimumGrant.compressed minimumGrant.fetched
    exact trace
  have indexRun : Fetched base initialized [(atOffset base 18, none, none)] ready := by
    obtain ⟨_, trace, rfl⟩ := init_equal mapping base conn initialized 2
      (read_put _ _ _) (fun h => (by decide : (2 : Fin 3) ≠ 0) h |>.elim)
      indexGrant.aligned indexGrant.compressed indexGrant.fetched
    exact trace
  refine ⟨savedTrace.append (connectRun.append (clockRun.append (minimumRun.append indexRun))),
    read_put _ _ _, ?_, ?_, ?_, ?_, rfl⟩
  · simp (disch := decide) only [ready, initialized, clockSaved, connected, registerAt, setPC, stageAt,
      read_put_other, wordRegs]
    rw [entryPreserved base sp s values physical 5 .x2 (by decide) (by decide)]
    simp (disch := decide) only [registerAt, stageAt, setPC, read_put_other, read_put]
  all_goals
    simp (disch := decide) only [ready, initialized, clockSaved, connected, registerAt, setPC, stageAt,
      read_put_other, read_put, wordRegs]

end Quic.SetLossTimer.RFC9002.RISCV64

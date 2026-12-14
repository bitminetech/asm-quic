import Expected.QuicSetLossTimerRFCRISCV64PeriodRun
import Proofs.QuicSetLossTimerRFCRISCV64PeriodSetup
import Proofs.QuicSetLossTimerRFCRISCV64PeriodCall
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (wordMem)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem period_run_equal : PeriodRunExpected := by
  intro mapping base sp conn index physical s fallback recovery leaf output off moved selected saved input
    prepared slot expected atPC atSP atConn atIndex moveGrant selectGrant saveGrant inputGrant outputGrant
    scratch aligned callGrant leafBase leafTarget leafEntry leafInputs
  obtain ⟨setup, preparedPC, preparedConn, preparedInput, preparedOutput, preparedSP, preparedConnSaved,
      preparedIndex, preparedMinimum, preparedSpaceBase, preparedMem⟩ :=
    period_setup_equal mapping base sp conn index physical s fallback atPC atSP atConn atIndex
      moveGrant selectGrant saveGrant inputGrant outputGrant scratch aligned
  let call := periodCallIndex fallback
  have callOffsetEq : callOffset call = off + 10 := by cases fallback <;> rfl
  have calleeEq : base + calleeOffset call = (base + Artifact.calleeOffset .linuxRV .pto) := by
    cases fallback <;> rfl
  have returnEq : base + BitVec.ofNat 64 (off + 10) + 4 = atOffset base (off + 14) := by
    cases fallback <;> unfold atOffset <;> simp only [BitVec.add_assoc] <;> rfl
  have valid : 2 ≤ call.val := by cases fallback <;> decide
  have run := period_call_equal mapping base prepared call leaf output valid
  simp only [callOffsetEq, calleeEq, returnEq] at run
  obtain ⟨t, entered, leafTrace, leafPatch, returned, afterPC, count⟩ :=
    run preparedPC callGrant.site.aligned callGrant.destination callGrant.site.compressed
      callGrant.stageCompressed callGrant.noLanding callGrant.site.fetched leafBase leafTarget leafEntry
  have entryReg (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC) (c : r ≠ .x1) :
      leaf.p.entry.regs.get? r = prepared.regs.get? r := by
    rw [leafEntry]
    simp only [afterCall, read_put_other _ _ _ _ a, read_put_other _ _ _ _ b, read_put_other _ _ _ _ c]
  have connEq : leaf.p.conn = conn :=
    Option.some.inj (leaf.conn.symm.trans ((entryReg .x10 (by decide) (by decide) (by decide)).trans preparedConn))
  have inputEq : leaf.p.spacePtr = sp + 48 :=
    Option.some.inj (leaf.space.symm.trans ((entryReg .x11 (by decide) (by decide) (by decide)).trans preparedInput))
  have outputEq : leaf.p.outPtr = sp + 56 :=
    Option.some.inj (leaf.output.symm.trans ((entryReg .x12 (by decide) (by decide) (by decide)).trans preparedOutput))
  have preserved (r : Register) (a : Quic.PTOPeriodUncapped.RISCV64.Preserved r) (b : r ≠ .x1) :
      t.regs.get? r = prepared.regs.get? r :=
    (returned.2.2 r a).trans (entryReg r a.1 a.2.1 b)
  have status := returned.2.1
  rw [leafInputs] at status
  have leafMem : leaf.p.entry.mem = (patchWord s physical slot).mem := by
    rw [leafEntry]
    exact preparedMem
  have finalMem := leafPatch
  unfold Quic.PTOPeriodUncapped.RISCV64.storeReference at finalMem
  rw [leafInputs] at finalMem
  change t.mem = (match expected.2 with
    | some value => (patchWord leaf.p.entry output.physical value).mem
    | none => leaf.p.entry.mem) at finalMem
  have other : Unchanged leaf.p.entry t := by
    intro reg outside
    apply returned.2.2
    unfold Quic.PTOPeriodUncapped.RISCV64.Preserved
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals intro eq; subst reg; exact outside (by decide)
  refine ⟨t, setup.append entered, ⟨leafTrace,other⟩, count, connEq, inputEq, outputEq, afterPC, status,
    (preserved .x2 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide) (by decide)).trans preparedSP,
    (preserved .x9 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide) (by decide)).trans preparedConnSaved,
    (preserved .x18 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide) (by decide)).trans preparedIndex,
    (preserved .x19 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide) (by decide)).trans preparedMinimum,
    (preserved .x20 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide) (by decide)).trans preparedSpaceBase, finalMem.trans ?_⟩
  cases expected.2 with
  | none => exact leafMem
  | some value => exact wordMem _ _ output.physical value leafMem

end Quic.SetLossTimer.RFC9002.RISCV64

import Expected.QuicSetLossTimerRISCV64LookupRun
import Proofs.QuicSetLossTimerRISCV64LookupPrepare
import Proofs.QuicSetLossTimerRISCV64SpaceCall
import Proofs.QuicSetLossTimerRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.Registered Quic.Put24.Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem lookup_run_equal : LookupRunExpected := by
  intro mapping base sp physical index s probe load leaf off moved stored input prepared call
    atPC atSP atIndex moveGrant storeGrant inputGrant outputGrant ram alignment callGrant
    leafBase loadSite leafState admission inputWord
  obtain ⟨prepare, preparedPC, preparedInput, preparedOutput, preparedSP, preparedConn,
      preparedIndex, preparedMin, preparedMem⟩ :=
    lookup_prepare_equal mapping base sp physical index s probe atPC atSP atIndex moveGrant
      storeGrant inputGrant outputGrant ram alignment
  have callOffsetEq : callOffset call = off + 8 := by cases probe <;> rfl
  have calleeEq : base + calleeOffset call = base - 4224 := by
    cases probe <;> rw [BitVec.sub_eq_add_neg] <;> rfl
  have returnEq : base + BitVec.ofNat 64 (off + 8) + 4 = atOffset base (off + 12) := by
    cases probe <;> unfold atOffset <;> simp only [BitVec.add_assoc] <;> rfl
  have validCall : call.val < 2 := by cases probe <;> decide
  have callEntered := space_call_equal mapping base prepared call load leaf validCall
  simp only [callOffsetEq, calleeEq, returnEq] at callEntered
  obtain ⟨t, edge, fetched, resultOutput, returned, status, returnedPC⟩ := callEntered
    preparedPC callGrant.site.aligned callGrant.destination callGrant.site.compressed
    callGrant.stageCompressed callGrant.noLanding callGrant.site.fetched leafBase loadSite leafState admission
  have saved (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notLink : r ≠ .x1) :
      leaf.machine.regs.get? r = prepared.regs.get? r := by
    rw [leafState]
    simp only [afterCall, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
      read_put_other _ _ _ _ notLink]
  have inputEq : leaf.context.p.input = sp + 48 := by
    apply Option.some.inj
    have src := leaf.context.inputReg
    rw [← admission.initial] at src
    exact src.symm.trans ((saved .x10 (by decide) (by decide) (by decide)).trans preparedInput)
  have outputEq : leaf.context.p.output = sp + 56 := by
    apply Option.some.inj
    have dst := leaf.context.outputReg
    rw [← admission.initial] at dst
    exact dst.symm.trans ((saved .x11 (by decide) (by decide) (by decide)).trans preparedOutput)
  have stackEq : leaf.context.stack = sp := by
    apply Option.some.inj
    have stack := leaf.context.stackReg
    rw [← admission.initial] at stack
    exact stack.symm.trans ((saved .x2 (by decide) (by decide) (by decide)).trans preparedSP)
  have trace := fetched
  change Quic.Space.RISCV64.registered.fetched load leaf
    (Quic.Space.Registered.trace .linuxRV ⟨load.actualEntry, leaf.context.p.input,
      leaf.context.p.output, leaf.context.stack, load.actualCall + 4⟩) t at trace
  rw [leafBase, inputEq, outputEq, stackEq, loadSite] at trace
  have advance : atOffset base (off + 8) + 4 = atOffset base (off + 12) := returnEq
  rw [advance] at trace
  have nonvolatile (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC)
      (c : r ≠ .x10) (d : r ≠ .x12) (e : r ≠ .x1) :
      t.machine.regs.get? r = prepared.regs.get? r :=
    (returned.2 r a b c d).trans (saved r a b e)
  have store := resultOutput.1
  change t.machine.mem = (patchWord leaf.machine leaf.context.p.physical
    (Quic.Space.Registered.result (mappedBytes leaf.context.mapping leaf.context.p.input 8))).mem at store
  rw [inputEq, inputWord] at store
  have leafMem : leaf.machine.mem = (patchWord s physical index).mem := by
    rw [leafState]
    exact preparedMem
  have patchEq : (patchWord leaf.machine leaf.context.p.physical (result index)).mem =
      (patchWord (patchWord s physical index) leaf.context.p.physical (result index)).mem := by
    simp only [patchWord, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,
      List.foldl_nil, patchRAM, leafMem]
  exact ⟨t, prepare.append edge, trace, returnedPC, status,
    (nonvolatile .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedSP,
    (nonvolatile .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedConn,
    (nonvolatile .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedIndex,
    (nonvolatile .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedMin,
    store.trans patchEq⟩

end Quic.SetLossTimer.RISCV64

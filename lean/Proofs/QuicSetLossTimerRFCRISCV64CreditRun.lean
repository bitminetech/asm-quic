import Expected.QuicSetLossTimerRFCRISCV64CreditRun
import Proofs.QuicSetLossTimerRFCRISCV64CreditSteps
import Proofs.QuicSetLossTimerRFCRISCV64CreditComparison
import Proofs.QuicSetLossTimerRFCRISCV64CreditRxAddress
import Proofs.QuicSetLossTimerRFCRISCV64CreditTxAddress
import Proofs.QuicSetLossTimerRFCRISCV64CreditFactor
import Proofs.QuicSetLossTimerRFCRISCV64CreditMultiply
import Proofs.QuicSetLossTimerRFCRISCV64CreditAdd
import Proofs.QuicSetLossTimerRFCRISCV64CreditCarry
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

theorem credit_run_equal : CreditRunExpected := by
  intro mapping base conn rxStatus txStatus rxMode txMode s rx tx need hi lo carry blocked pointer
    rxAddr rxRead factor lower upper txAddr txRead added carried highLt highNe lowLt
    firstBranch secondBranch thirdBranch t atPC atConn
    grantRxAddr grantRxRead grantFactor grantLower mLower zLower grantUpper mUpper zUpper
    grantTxAddr grantTxRead grantAdd grantCarry grantFirst grantSecond grantThird
  have rxAddress : pointer + 305 = conn + 0x930 := by simp [pointer, BitVec.add_assoc]
  have txAddress : pointer + 313 = conn + 0x938 := by simp [pointer, BitVec.add_assoc]
  obtain ⟨_, addressRx, rfl⟩ := credit_rx_address_equal mapping base conn s atPC atConn
    grantRxAddr.site.aligned grantRxAddr.site.compressed grantRxAddr.noLanding grantRxAddr.site.fetched
  have receive : Fetched base rxAddr [(atOffset base 94, some (conn + 0x930, 8), none)] rxRead := by
    have grant : ReadGrant mapping base rxAddr 94 98 (pointer + 305) rxStatus rxMode := by rw [rxAddress]; exact grantRxRead
    have run := credit_steps_equal.1 mapping base pointer rxStatus rxMode rxAddr 2
      (read_put _ _ _) (by simp (disch := decide) only [creditReadSite, creditReadPointer, rxAddr,
        registerAt, stageAt, setPC, read_put, read_put_other]) grant
    change Fetched base rxAddr [(atOffset base 94, some (pointer + 305, 8), none)]
      (registerAt rxAddr base 98 .x5 (mappedBytes mapping (pointer + 305) 8)) at run
    rw [rxAddress] at run
    exact run
  obtain ⟨_, loadFactor, rfl⟩ := credit_factor_equal mapping base rxRead (read_put _ _ _)
    grantFactor.aligned grantFactor.compressed grantFactor.fetched
  have factor5Raw : (stageAt factor base 104).regs.get? .x5 = some rx := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have factor5 : (rX_bits (.Regidx 5)).run (stageAt factor base 104) =
      .ok rx (stageAt factor base 104) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ factor5Raw
  have factor6Raw : (stageAt factor base 104).regs.get? .x6 = some (3 : Word) := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have factor6 : (rX_bits (.Regidx 6)).run (stageAt factor base 104) =
      .ok (3 : Word) (stageAt factor base 104) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ factor6Raw
  have nextLower : base + BitVec.ofNat 64 (multiplyOffset false) + 4 = atOffset base 104 := by
    simp only [multiplyOffset, Bool.false_eq_true, if_false, if_true, atOffset, BitVec.add_assoc]
    rfl
  have mulLower := credit_multiply_equal mapping base rx factor false (read_put _ _ _)
  rw [nextLower] at mulLower
  have mulLower := mulLower factor5 factor6 grantLower.site.aligned grantLower.site.compressed
    grantLower.noLanding mLower zLower grantLower.site.fetched
  have mulLower : Fetched base factor [(atOffset base 100, none, none)] lower := by
    simpa only [multiplyState, nextLower] using mulLower
  have lower5Raw : (stageAt lower base 108).regs.get? .x5 = some rx := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have lower5 : (rX_bits (.Regidx 5)).run (stageAt lower base 108) =
      .ok rx (stageAt lower base 108) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ lower5Raw
  have lower6Raw : (stageAt lower base 108).regs.get? .x6 = some (3 : Word) := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have lower6 : (rX_bits (.Regidx 6)).run (stageAt lower base 108) =
      .ok (3 : Word) (stageAt lower base 108) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ lower6Raw
  have nextUpper : base + BitVec.ofNat 64 (multiplyOffset true) + 4 = atOffset base 108 := by
    simp only [multiplyOffset, Bool.false_eq_true, if_false, if_true, atOffset, BitVec.add_assoc]
    rfl
  have mulUpper := credit_multiply_equal mapping base rx lower true (read_put _ _ _)
  rw [nextUpper] at mulUpper
  have mulUpper := mulUpper lower5 lower6 grantUpper.site.aligned grantUpper.site.compressed
    grantUpper.noLanding mUpper zUpper grantUpper.site.fetched
  have mulUpper : Fetched base lower [(atOffset base 104, none, none)] upper := by
    simpa only [multiplyState, nextUpper] using mulUpper

  have keepConn : upper.regs.get? .x9 = some conn := by
    simp (disch := decide) only [upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC,
      read_put_other, atConn]
  obtain ⟨_, addressTx, rfl⟩ := credit_tx_address_equal mapping base conn upper (read_put _ _ _) keepConn
    grantTxAddr.site.aligned grantTxAddr.site.compressed grantTxAddr.noLanding grantTxAddr.site.fetched
  have transmit : Fetched base txAddr [(atOffset base 112, some (conn + 0x938, 8), none)] txRead := by
    have grant : ReadGrant mapping base txAddr 112 116 (pointer + 313) txStatus txMode := by rw [txAddress]; exact grantTxRead
    have run := credit_steps_equal.1 mapping base pointer txStatus txMode txAddr 3
      (read_put _ _ _) (by simp (disch := decide) only [creditReadSite, creditReadPointer, txAddr,
        registerAt, stageAt, setPC, read_put, read_put_other]) grant
    change Fetched base txAddr [(atOffset base 112, some (pointer + 313, 8), none)]
      (registerAt txAddr base 116 .x5 (mappedBytes mapping (pointer + 313) 8)) at run
    rw [txAddress] at run
    exact run
  have sentReg : txRead.regs.get? .x5 = some tx := by
    simp (disch := decide) only [txRead, registerAt, stageAt, setPC, read_put, read_put_other]
  obtain ⟨_, addRun, rfl⟩ := credit_add_equal mapping base tx txRead (read_put _ _ _) sentReg
    grantAdd.site.aligned grantAdd.site.compressed grantAdd.noLanding grantAdd.site.fetched
  have addedTx : added.regs.get? .x5 = some tx := by
    simp (disch := decide) only [added, registerAt, stageAt, setPC, read_put_other, sentReg]
  have addedNeed : added.regs.get? .x6 = some need := by
    simp (disch := decide) only [added, registerAt, stageAt, setPC, read_put, read_put_other]
  obtain ⟨_, carryRun, rfl⟩ := credit_carry_equal mapping base tx need added (read_put _ _ _)
    addedTx addedNeed grantCarry.site.aligned grantCarry.site.compressed grantCarry.noLanding grantCarry.site.fetched
  have initialRun : Fetched base s _ carried := addressRx.append (receive.append
    (loadFactor.append (mulLower.append (mulUpper.append
    (addressTx.append (transmit.append (addRun.append carryRun)))))))
  have lessIff : (highLt ∨ (¬highNe ∧ lowLt)) ↔ blocked := by
    simpa [highLt, highNe, lowLt, blocked, hi, lo, carry, need] using credit_comparison_equal rx tx
  have firstPC : carried.regs.get? .PC = some (atOffset base 124) := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have first28Raw : (stageAt carried base 128).regs.get? .x28 = some hi := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have first28 : (rX_bits (.Regidx 28)).run (stageAt carried base 128) =
      .ok hi (stageAt carried base 128) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x28 _ first28Raw
  have first29Raw : (stageAt carried base 128).regs.get? .x29 = some carry := by
    simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other]
  have first29 : (rX_bits (.Regidx 29)).run (stageAt carried base 128) =
      .ok carry (stageAt carried base 128) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x29 _ first29Raw
  have firstRun := credit_steps_equal.2 mapping base hi carry carried 2
    firstPC first28 first29 grantFirst
  have firstRun : Fetched base carried [(atOffset base 124, none, none)] firstBranch := firstRun
  have traceEq : creditRunTrace base conn rx tx =
      [(atOffset base 90, none, none), (atOffset base 94, some (conn + 0x930, 8), none),
        (atOffset base 98, none, none), (atOffset base 100, none, none), (atOffset base 104, none, none),
        (atOffset base 108, none, none), (atOffset base 112, some (conn + 0x938, 8), none),
        (atOffset base 116, none, none), (atOffset base 120, none, none), (atOffset base 124, none, none)] ++
      if highLt then [] else [(atOffset base 128, none, none)] ++
        if highNe then [] else [(atOffset base 132, none, none)] := rfl
  by_cases hlt : highLt
  · have highTaken := decide_eq_true hlt
    have isBlocked := lessIff.mp (Or.inl hlt)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [traceEq, List.append_nil, t, if_pos hlt, creditBranchSite, takeBranch,
        highTaken] using initialRun.append firstRun
    all_goals simp (disch := decide) only [t, firstBranch, branchAt, highTaken, if_pos hlt, if_pos isBlocked,
      if_true, carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, atConn] <;> rfl
  · have highNotTaken := decide_eq_false hlt
    have secondPC : firstBranch.regs.get? .PC = some (atOffset base 128) := by
      simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, branchAt, highNotTaken, Bool.false_eq_true, if_false]
    have second28Raw : (stageAt firstBranch base 132).regs.get? .x28 = some hi := by
      simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, branchAt, highNotTaken, Bool.false_eq_true, if_false]
    have second28 : (rX_bits (.Regidx 28)).run (stageAt firstBranch base 132) =
        .ok hi (stageAt firstBranch base 132) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x28 _ second28Raw
    have second29Raw : (stageAt firstBranch base 132).regs.get? .x29 = some carry := by
      simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, branchAt, highNotTaken, Bool.false_eq_true, if_false]
    have second29 : (rX_bits (.Regidx 29)).run (stageAt firstBranch base 132) =
        .ok carry (stageAt firstBranch base 132) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x29 _ second29Raw
    have secondRun := credit_steps_equal.2 mapping base hi carry firstBranch 3
      secondPC second28 second29 (grantSecond hlt)
    have decision : (hi != carry) = decide highNe := by
      by_cases h : hi = carry
      · simp [highNe, h]
      · have v : (hi != carry) = true := bne_iff_ne.mpr h
        rw [v, decide_eq_true h]
    have next : Fetched base firstBranch [(atOffset base 128, none, none)] secondBranch := by
      simpa only [creditBranchSite, takeBranch, decision, secondBranch] using secondRun
    by_cases hne : highNe
    · have neTaken := decide_eq_true hne
      have noBlock : ¬blocked := fun h => (lessIff.mpr h).elim hlt (fun l => l.1 hne)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [traceEq, List.append_nil, t, if_neg hlt, if_pos hne] using initialRun.append (firstRun.append next)
      all_goals simp (disch := decide) only [t, firstBranch, secondBranch, branchAt, highNotTaken, neTaken,
        Bool.false_eq_true, if_false, if_pos hne, if_neg hlt, if_neg noBlock, if_true,
        carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, atConn] <;> rfl
    · have neNotTaken := decide_eq_false hne
      have thirdPC : secondBranch.regs.get? .PC = some (atOffset base 132) := by
        simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, secondBranch, branchAt, highNotTaken, neNotTaken, Bool.false_eq_true, if_false]
      have third7Raw : (stageAt secondBranch base 136).regs.get? .x7 = some lo := by
        simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, secondBranch, branchAt, highNotTaken, neNotTaken, Bool.false_eq_true, if_false]
      have third7 : (rX_bits (.Regidx 7)).run (stageAt secondBranch base 136) =
          .ok lo (stageAt secondBranch base 136) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x7 _ third7Raw
      have third6Raw : (stageAt secondBranch base 136).regs.get? .x6 = some need := by
        simp (disch := decide) only [carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, firstBranch, secondBranch, branchAt, highNotTaken, neNotTaken, Bool.false_eq_true, if_false]
      have third6 : (rX_bits (.Regidx 6)).run (stageAt secondBranch base 136) =
          .ok need (stageAt secondBranch base 136) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ third6Raw
      have thirdRun := credit_steps_equal.2 mapping base lo need secondBranch 4
        thirdPC third7 third6 (grantThird hlt hne)
      have thirdRun : Fetched base secondBranch [(atOffset base 132, none, none)] thirdBranch := thirdRun
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [traceEq, List.append_assoc, t, if_neg hlt, if_neg hne] using
          initialRun.append (firstRun.append (next.append thirdRun))
      all_goals
        by_cases h : lowLt
        · have taken := decide_eq_true h
          have isBlocked := lessIff.mp (Or.inr ⟨hne, h⟩)
          simp (disch := decide) only [t, firstBranch, secondBranch, thirdBranch, branchAt,
            if_neg hlt, if_neg hne, if_pos isBlocked, highNotTaken, neNotTaken, taken,
            Bool.false_eq_true, if_false, if_true, carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, atConn] <;> rfl
        · have untaken := decide_eq_false h
          have noBlock : ¬blocked := fun b => (lessIff.mpr b).elim hlt (fun l => h l.2)
          simp (disch := decide) only [t, firstBranch, secondBranch, thirdBranch, branchAt,
            if_neg hlt, if_neg hne, if_neg noBlock, highNotTaken, neNotTaken, untaken,
            Bool.false_eq_true, if_false, carried, added, txRead, txAddr, upper, lower, factor, rxRead, rxAddr, registerAt, stageAt, setPC, read_put, read_put_other, atConn] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64

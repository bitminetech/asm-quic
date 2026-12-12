import Expected.QuicIdleResetRISCV64Select
import Proofs.QuicIdleResetRISCV64Memory

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem readX2 (s : RAMMachine) (v : Word) (h : s.regs.get? .x2 = some v) :
    (rX_bits (r 2)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x2 v h

theorem readX5 (s : RAMMachine) (v : Word) (h : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x5 v h

theorem readX6 (s : RAMMachine) (v : Word) (h : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x6 v h

theorem readX7 (s : RAMMachine) (v : Word) (h : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x7 v h

theorem readX10 (s : RAMMachine) (v : Word) (h : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x10 v h

theorem readX11 (s : RAMMachine) (v : Word) (h : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x11 v h

theorem readX12 (s : RAMMachine) (v : Word) (h : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x12 v h

theorem readX13 (s : RAMMachine) (v : Word) (h : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x13 v h


theorem convert_equal : ConvertExpected := by
  intro c e s frame pc peer limit
  let pm := (inputs c).peerMs
  have limitVal : thresholdWord.toNat = maxMilliseconds := by decide
  have stage6 : (staged c s 14).regs.get? .x6 = some pm :=
    (read_put_other _ _ _ _ (by decide)).trans peer
  have stage7 : (staged c s 14).regs.get? .x7 = some thresholdWord :=
    (read_put_other _ _ _ _ (by decide)).trans limit
  have target : address c.base 56 + (16 : BitVec 13).signExtend 64 = address c.base 72 :=
    addressAdd c.base 56 16
  have aligned : Sail.BitVec.access (address c.base (4 * 14) + (16 : BitVec 13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (address c.base 56 + (16 : BitVec 13).signExtend 64) 0 = 0#1
    rw [target]
    exact codeEven c e 18
  have h := branch_equal c e s frame 14 0x0063e863 16 (r 7) (r 6) .BLTU thresholdWord pm
    rfl (Or.inr (Or.inl rfl)) pc aligned (readX7 _ _ stage7) (readX6 _ _ stage6)
  dsimp only at h
  have flag : branchResult thresholdWord pm .BLTU = decide (maxMilliseconds < pm.toNat) := by
    unfold branchResult
    rw [limitVal]
  by_cases above : maxMilliseconds < pm.toNat
  · let q := put (put s .nextPC (address c.base 72)) .PC (address c.base 72)
    change Fetched s [plain c 56] (put (put s .nextPC _) .PC _) ∧ Frame c (put (put s .nextPC _) .PC _) at h
    rw [flag, decide_eq_true above] at h
    simp only [if_true] at h
    rw [target] at h
    have atPC : q.regs.get? .PC = some (address c.base 72) := read_put _ _ _
    let t := doneReg c q 18 .x6 disabled
    have finish := addImmediateStep c e q h.2 18 0xfff00313 (-1) (r 0) (r 6) .x6
      0 disabled rfl atPC rfl rfl (by decide) (by simp [preserved,ScratchRegister])
    refine ⟨t, ?_, finish.2, rfl, read_put _ _ _, ?_, ?_⟩
    · rw [convertTrace, if_pos above]
      exact join h.1 finish.1
    · rw [convertedPeer, if_pos above]
      simp (disch := decide) only [t, doneReg, read_put_other, read_put]
    · intro reg pc' next' x6 x7
      simp (disch := assumption) only [t, q, doneReg, staged, read_put_other]
  · let q := put (put s .nextPC (address c.base 60)) .PC (address c.base 60)
    rw [flag, decide_eq_false above] at h
    simp only [Bool.false_eq_true, if_false] at h
    have atPC : q.regs.get? .PC = some (address c.base 60) := read_put _ _ _
    let m := doneReg c q 15 .x7 1000
    have step15 := addImmediateStep c e q h.2 15 0x3e800393 1000 (r 0) (r 7) .x7
      0 1000 rfl atPC rfl rfl (by decide) (by simp [preserved,ScratchRegister])
    have pcM : m.regs.get? .PC = some (address c.base 64) := read_put _ _ _
    have peerM : (staged c m 16).regs.get? .x6 = some pm := by
      simp (disch := decide) only [staged, m, q, doneReg, read_put_other, peer, pm]
    have factor : (staged c m 16).regs.get? .x7 = some 1000 := by
      simp (disch := decide) only [staged, m, doneReg, read_put_other, read_put]
    let p := doneReg c m 16 .x6 (pm * 1000)
    have step16 := multiplyStep c e m step15.2 16 0x02730333 (r 6) (r 7) (r 6) .x6
      pm 1000 (pm * 1000) rfl pcM (readX6 _ _ peerM) (readX7 _ _ factor) rfl
      (by decide) (by simp [preserved,ScratchRegister])
    have pcP : p.regs.get? .PC = some (address c.base 68) := read_put _ _ _
    have endAt : address c.base 68 + (8 : BitVec 21).signExtend 64 = address c.base 76 :=
      addressAdd c.base 68 8
    have jumpOK : Sail.BitVec.access (address c.base (4 * 17) + (8 : BitVec 21).signExtend 64) 0 = 0#1 := by
      change Sail.BitVec.access (address c.base 68 + (8 : BitVec 21).signExtend 64) 0 = 0#1
      rw [endAt]
      exact codeEven c e 19
    have step17 := jump_equal c e p step16.2 17 0x0080006f 8 false rfl pcP jumpOK
    change Fetched p [plain c 68] (jumped c p 17 (address c.base 68 + (8 : BitVec 21).signExtend 64) false) ∧ _ at step17
    rw [endAt] at step17
    let t := jumped c p 17 (address c.base 76) false
    refine ⟨t, ?_, step17.2, rfl, read_put _ _ _, ?_, ?_⟩
    · rw [convertTrace, if_neg above]
      exact join h.1 (join step15.1 (join step16.1 step17.1))
    · rw [convertedPeer, if_neg above]
      simp (disch := decide) only [t, p, jumped, doneReg, Bool.false_eq_true, if_false, read_put_other, read_put, pm]
    · intro reg pc' next' x6 x7
      simp (disch := assumption) only [t, p, m, q, jumped, doneReg, staged, Bool.false_eq_true, if_false, read_put_other]

private theorem convertValue (ms : Word) : convertedPeer ms = saturatedMicros ms := by
  unfold convertedPeer saturatedMicros
  by_cases h : maxMilliseconds < ms.toNat
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem minimumPeer (locWord ms : Word) :
    idleWait locWord ms =
      if locWord = 0 then convertedPeer ms else
        if convertedPeer ms = 0 then locWord else
          if (convertedPeer ms).toNat ≤ locWord.toNat then convertedPeer ms else locWord := by
  unfold idleWait smallerNonzero
  rw [convertValue]
  by_cases loc : locWord = 0
  · simp only [if_pos loc]
  · simp only [if_neg loc]
    by_cases pr : saturatedMicros ms = 0
    · simp only [pr, true_or, if_true]
    · simp only [pr, false_or, if_false]
      by_cases h : (saturatedMicros ms).toNat ≤ locWord.toNat
      · have no : ¬locWord.toNat < (saturatedMicros ms).toNat := by omega
        simp only [if_pos h, if_neg no]
      · have yes : locWord.toNat < (saturatedMicros ms).toNat := by omega
        simp only [if_neg h, if_pos yes]

private theorem selected (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (address c.base 88))
    (value : s.regs.get? .x5 = some (inputs c).localUs) :
    let t := doneReg c s 22 .x6 (inputs c).localUs
    Fetched s [plain c 88] t ∧ Frame c t := by
  let locWord := (inputs c).localUs
  have atLocal : (staged c s 22).regs.get? .x5 = some locWord :=
    (read_put_other _ _ _ _ (by decide)).trans value
  have written : (wX_bits (r 6) (locWord + (0 : BitVec 12).signExtend 64)).run (staged c s 22) =
      .ok () (put (staged c s 22) .x6 locWord) := by
    have zero : (0 : BitVec 12).signExtend 64 = 0#64 := rfl
    rw [zero, BitVec.add_zero]
    rfl
  exact addImmediateStep c e s frame 22 0x00028313 0 (r 5) (r 6) .x6
    locWord locWord rfl pc (readX5 _ _ atLocal) written (by decide) (by simp [preserved,ScratchRegister])

theorem choose_equal : ChooseExpected := by
  intro c e s frame ip atLocal atPeer
  let locWord := (inputs c).localUs
  let peer := convertedPeer (inputs c).peerMs
  have value : idleWait (inputs c).localUs (inputs c).peerMs =
      if locWord = 0 then peer else if peer = 0 then locWord else if peer.toNat ≤ locWord.toNat then peer else locWord :=
    minimumPeer locWord (inputs c).peerMs
  have taken19 : address c.base 76 + (16 : BitVec 13).signExtend 64 = address c.base 92 :=
    addressAdd c.base 76 16
  have align19 : Sail.BitVec.access (address c.base (4 * 19) + (16 : BitVec 13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (address c.base 76 + (16 : BitVec 13).signExtend 64) 0 = 0#1
    rw [taken19]
    exact codeEven c e 23
  have stage19 : (staged c s 19).regs.get? .x5 = some locWord :=
    (read_put_other _ _ _ _ (by decide)).trans atLocal
  have step19 := branch_equal c e s frame 19 0x00028863 16 (r 5) (r 0) .BEQ locWord 0
    rfl (Or.inr (Or.inr (Or.inl rfl))) ip align19 (readX5 _ _ stage19) rfl
  have flag19 : branchResult locWord 0 .BEQ = decide (locWord = 0) := rfl
  rw [flag19] at step19
  by_cases lz : locWord = 0
  · rw [decide_eq_true lz] at step19
    simp only [if_true] at step19
    change Fetched s [plain c 76] (put (put s .nextPC _) .PC _) ∧ Frame c (put (put s .nextPC _) .PC _) at step19
    rw [taken19] at step19
    let t := put (put s .nextPC (address c.base 92)) .PC (address c.base 92)
    rw [if_pos lz] at value
    refine ⟨t, ?_, step19.2, rfl, read_put _ _ _, ?_, ?_⟩
    · change Fetched s (plain c 76 :: if locWord = 0 then [] else _) t
      rw [if_pos lz]
      exact step19.1
    · rw [value]
      simp (disch := decide) only [t, read_put_other]
      exact atPeer
    · intro reg npc nn nx
      simp (disch := assumption) only [t, read_put_other]
  · rw [decide_eq_false lz] at step19
    simp only [Bool.false_eq_true, if_false] at step19
    let q := put (put s .nextPC (address c.base 80)) .PC (address c.base 80)
    have atQ : q.regs.get? .PC = some (address c.base 80) := read_put _ _ _
    have taken20 : address c.base 80 + (8 : BitVec 13).signExtend 64 = address c.base 88 :=
      addressAdd c.base 80 8
    have align20 : Sail.BitVec.access (address c.base (4 * 20) + (8 : BitVec 13).signExtend 64) 0 = 0#1 := by
      change Sail.BitVec.access (address c.base 80 + (8 : BitVec 13).signExtend 64) 0 = 0#1
      rw [taken20]
      exact codeEven c e 22
    have stage20 : (staged c q 20).regs.get? .x6 = some peer := by
      simp (disch := decide) only [staged, q, read_put_other]
      exact atPeer
    have step20 := branch_equal c e q step19.2 20 0x00030463 8 (r 6) (r 0) .BEQ peer 0
      rfl (Or.inr (Or.inr (Or.inl rfl))) atQ align20 (readX6 _ _ stage20) rfl
    have flag20 : branchResult peer 0 .BEQ = decide (peer = 0) := rfl
    rw [flag20] at step20
    by_cases pz : peer = 0
    · rw [decide_eq_true pz] at step20
      simp only [if_true] at step20
      change Fetched q [plain c 80] (put (put q .nextPC _) .PC _) ∧ Frame c (put (put q .nextPC _) .PC _) at step20
      rw [taken20] at step20
      let m := put (put q .nextPC (address c.base 88)) .PC (address c.base 88)
      have pcM : m.regs.get? .PC = some (address c.base 88) := read_put _ _ _
      have valueM : m.regs.get? .x5 = some locWord := by
        simp (disch := decide) only [m,q,read_put_other]
        exact atLocal
      have tail := selected c e m step20.2 pcM valueM
      let t := doneReg c m 22 .x6 locWord
      rw [if_neg lz, if_pos pz] at value
      refine ⟨t, ?_, tail.2, rfl, read_put _ _ _, ?_, ?_⟩
      · change Fetched s (plain c 76 :: if locWord = 0 then [] else
          plain c 80 :: if peer = 0 then [plain c 88] else _) t
        rw [if_neg lz, if_pos pz]
        exact join step19.1 (join step20.1 tail.1)
      · rw [value]
        simp (disch := decide) only [t, doneReg, read_put_other, read_put]
      · intro reg npc nn nx
        simp (disch := assumption) only [t,m,q,doneReg,staged,read_put_other]
    · rw [decide_eq_false pz] at step20
      simp only [Bool.false_eq_true, if_false] at step20
      let m := put (put q .nextPC (address c.base 84)) .PC (address c.base 84)
      have pcM : m.regs.get? .PC = some (address c.base 84) := read_put _ _ _
      have stage5 : (staged c m 21).regs.get? .x5 = some locWord := by
        simp (disch := decide) only [staged, m, q, read_put_other]
        exact atLocal
      have stage6 : (staged c m 21).regs.get? .x6 = some peer := by
        simp (disch := decide) only [staged, m, q, read_put_other]
        exact atPeer
      have taken21 : address c.base 84 + (8 : BitVec 13).signExtend 64 = address c.base 92 :=
        addressAdd c.base 84 8
      have align21 : Sail.BitVec.access (address c.base (4 * 21) + (8 : BitVec 13).signExtend 64) 0 = 0#1 := by
        change Sail.BitVec.access (address c.base 84 + (8 : BitVec 13).signExtend 64) 0 = 0#1
        rw [taken21]
        exact codeEven c e 23
      have step21 := branch_equal c e m step20.2 21 0x0062f463 8 (r 5) (r 6) .BGEU locWord peer
        rfl (Or.inl rfl) pcM align21 (readX5 _ _ stage5) (readX6 _ _ stage6)
      have flag21 : branchResult locWord peer .BGEU = decide (peer.toNat ≤ locWord.toNat) := rfl
      rw [flag21] at step21
      by_cases le : peer.toNat ≤ locWord.toNat
      · rw [decide_eq_true le] at step21
        simp only [if_true] at step21
        change Fetched m [plain c 84] (put (put m .nextPC _) .PC _) ∧ Frame c (put (put m .nextPC _) .PC _) at step21
        rw [taken21] at step21
        let t := put (put m .nextPC (address c.base 92)) .PC (address c.base 92)
        rw [if_neg lz, if_neg pz, if_pos le] at value
        refine ⟨t, ?_, step21.2, rfl, read_put _ _ _, ?_, ?_⟩
        · change Fetched s (plain c 76 :: if locWord = 0 then [] else
            plain c 80 :: if peer = 0 then [plain c 88] else
              plain c 84 :: if peer.toNat ≤ locWord.toNat then [] else [plain c 88]) t
          rw [if_neg lz, if_neg pz, if_pos le]
          exact join step19.1 (join step20.1 step21.1)
        · rw [value]
          simp (disch := decide) only [t, m, q, read_put_other]
          exact atPeer
        · intro reg npc nn nx
          simp (disch := assumption) only [t,m,q,read_put_other]
      · rw [decide_eq_false le] at step21
        simp only [Bool.false_eq_true, if_false] at step21
        let n := put (put m .nextPC (address c.base 88)) .PC (address c.base 88)
        have pcN : n.regs.get? .PC = some (address c.base 88) := read_put _ _ _
        have valueN : n.regs.get? .x5 = some locWord := by
          simp (disch := decide) only [n,m,q,read_put_other]
          exact atLocal
        have tail := selected c e n step21.2 pcN valueN
        let t := doneReg c n 22 .x6 locWord
        rw [if_neg lz, if_neg pz, if_neg le] at value
        refine ⟨t, ?_, tail.2, rfl, read_put _ _ _, ?_, ?_⟩
        · change Fetched s (plain c 76 :: if locWord = 0 then [] else
            plain c 80 :: if peer = 0 then [plain c 88] else
              plain c 84 :: if peer.toNat ≤ locWord.toNat then [] else [plain c 88]) t
          rw [if_neg lz, if_neg pz, if_neg le]
          exact join step19.1 (join step20.1 (join step21.1 tail.1))
        · rw [value]
          simp (disch := decide) only [t, doneReg, read_put_other, read_put]
        · intro reg npc nn nx
          simp (disch := assumption) only [t,n,m,q,doneReg,staged,read_put_other]

end Quic.IdleReset.RISCV64

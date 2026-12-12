import Expected.QuicIdleResetRISCV64Call
import Proofs.QuicIdleResetRISCV64Select

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem restoreStoreReg (c : Invocation) (s : RAMMachine) (j : Nat) (a v : Word)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (doneStore c s j a v).regs.get? reg = s.regs.get? reg := by
  unfold doneStore
  rw [read_put_other _ _ _ _ pc]
  rw [wordRegs]
  exact read_put_other _ _ _ _ next

theorem evenSub720 (c : Invocation) (e : Entry c) : Sail.BitVec.access (ptoBase c) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have h := e.codeAlign
  change (c.base - 720#64).toNat % 2 = 0
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem prepare_call_equal : PrepareCallExpected := by
  intro c e s frame ip sp wait conn
  let f := frameBase c
  let waitValue := waitWord c
  have taken23 : address c.base 92 + (96 : BitVec 13).signExtend 64 = address c.base 188 :=
    addressAdd c.base 92 96
  have align23 : Sail.BitVec.access (address c.base (4 * 23) + (96 : BitVec 13).signExtend 64) 0 = 0#1 := by
    change Sail.BitVec.access (address c.base 92 + (96 : BitVec 13).signExtend 64) 0 = 0#1
    rw [taken23]
    exact codeEven c e 47
  have stage23 : (staged c s 23).regs.get? .x6 = some waitValue :=
    (read_put_other _ _ _ _ (by decide)).trans wait
  have step23 := branch_equal c e s frame 23 0x06030063 96 (r 6) (r 0) .BEQ waitValue 0
    rfl (Or.inr (Or.inr (Or.inl rfl))) ip align23 (readX6 _ _ stage23) rfl
  have flag : branchResult waitValue 0 .BEQ = decide (waitWord c = 0) := rfl
  rw [flag] at step23
  by_cases disabled : waitWord c = 0
  · rw [decide_eq_true disabled] at step23
    simp only [if_true] at step23
    change Fetched s [plain c 92] (put (put s .nextPC _) .PC _) ∧ Frame c (put (put s .nextPC _) .PC _) at step23
    rw [taken23] at step23
    let t := put (put s .nextPC (address c.base 188)) .PC (address c.base 188)
    refine ⟨t, ?_, step23.2, ?_⟩
    · rw [callTrace, if_pos disabled]
      exact step23.1
    · rw [if_pos disabled]
      refine ⟨read_put _ _ _, ?_,rfl⟩
      simp (disch := decide) only [t, read_put_other]
      exact sp
  · rw [decide_eq_false disabled] at step23
    simp only [Bool.false_eq_true, if_false] at step23
    let q := put (put s .nextPC (address c.base 96)) .PC (address c.base 96)
    have atQ : q.regs.get? .PC = some (address c.base 96) := read_put _ _ _
    have spQ : q.regs.get? .x2 = some f := by
      simp (disch := decide) only [q, read_put_other]
      exact sp
    have sp24 : (staged c q 24).regs.get? .x2 = some f :=
      (read_put_other _ _ _ _ (by decide)).trans spQ
    have wait24 : (staged c q 24).regs.get? .x6 = some waitValue := by
      simp (disch := decide) only [staged, q, read_put_other]
      exact wait
    let a := doneStore c q 24 (slot c 4) waitValue
    have step24 := storeStep c e q step23.2 24 0x02613023 32 (r 6) (r 2)
      waitValue f (slot c 4) rfl atQ rfl (readX2 _ _ spQ) (readX2 _ _ sp24)
      (readX6 _ _ wait24) (localSlot c 4 (by decide)) (slotAlign c e 4)
    have pcA : a.regs.get? .PC = some (address c.base 100) := read_put _ _ _
    let b := doneReg c a 25 .x5 2
    have step25 := addImmediateStep c e a step24.2 25 0x00200293 2 (r 0) (r 5) .x5
      0 2 rfl pcA rfl rfl (by decide) (by simp [preserved,ScratchRegister])
    have pcB : b.regs.get? .PC = some (address c.base 104) := read_put _ _ _
    have spB : b.regs.get? .x2 = some f := by
      simp (disch := decide) only [b, a, doneReg, staged, read_put_other, restoreStoreReg]
      exact spQ
    have sp26 : (staged c b 26).regs.get? .x2 = some f :=
      (read_put_other _ _ _ _ (by decide)).trans spB
    have space26 : (staged c b 26).regs.get? .x5 = some 2 := by
      simp (disch := decide) only [staged, b, doneReg, read_put_other, read_put]
    let d := doneStore c b 26 (slot c 5) 2
    have step26 := storeStep c e b step25.2 26 0x02513423 40 (r 5) (r 2)
      2 f (slot c 5) rfl pcB rfl (readX2 _ _ spB) (readX2 _ _ sp26)
      (readX5 _ _ space26) (localSlot c 5 (by decide)) (slotAlign c e 5)
    have pcD : d.regs.get? .PC = some (address c.base 108) := read_put _ _ _
    have spD : d.regs.get? .x2 = some f :=
      (restoreStoreReg c b 26 _ _ .x2 (by decide) (by decide)).trans spB
    have sp27 : (staged c d 27).regs.get? .x2 = some f :=
      (read_put_other _ _ _ _ (by decide)).trans spD
    let g := doneReg c d 27 .x11 (slot c 5)
    have step27 := addImmediateStep c e d step26.2 27 0x02810593 40 (r 2) (r 11) .x11
      f (slot c 5) rfl pcD (readX2 _ _ sp27) rfl (by decide) (by simp [preserved,ScratchRegister])
    have pcG : g.regs.get? .PC = some (address c.base 112) := read_put _ _ _
    have sp28 : (staged c g 28).regs.get? .x2 = some f := by
      simp (disch := decide) only [staged, g, doneReg, read_put_other]
      exact spD
    let k := doneReg c g 28 .x12 (slot c 6)
    have step28 := addImmediateStep c e g step27.2 28 0x03010613 48 (r 2) (r 12) .x12
      f (slot c 6) rfl pcG (readX2 _ _ sp28) rfl (by decide) (by simp [preserved,ScratchRegister])
    have pcK : k.regs.get? .PC = some (address c.base 116) := read_put _ _ _
    have dest : address c.base 116 + (-836 : BitVec 21).signExtend 64 = ptoBase c := by
      change c.base + 116#64 + (-836#64) = c.base - 720#64
      bv_omega
    have jumpOK : Sail.BitVec.access (address c.base (4 * 29) + (-836 : BitVec 21).signExtend 64) 0 = 0#1 := by
      change Sail.BitVec.access (address c.base 116 + (-836 : BitVec 21).signExtend 64) 0 = 0#1
      rw [dest]
      exact evenSub720 c e
    have step29 := jump_equal c e k step28.2 29 0xcbdff0ef (-836) true rfl pcK jumpOK
    change Fetched k [plain c 116] (jumped c k 29
      (address c.base 116 + (-836 : BitVec 21).signExtend 64) true) ∧ _ at step29
    rw [dest] at step29
    let t := jumped c k 29 (ptoBase c) true
    refine ⟨t, ?_, step29.2, ?_⟩
    · rw [callTrace, if_neg disabled]
      exact join step23.1 (join step24.1 (join step25.1 (join step26.1 (join step27.1 (join step28.1 step29.1)))))
    · rw [if_neg disabled]
      refine ⟨⟨read_put _ _ _, ?_, ?_, ?_, ?_, ?_⟩,rfl⟩
      · simp (disch := decide) only [t, jumped, if_true, read_put_other, read_put, continuation]
      · simp (disch := decide) only [t,k,g,jumped,doneReg,staged,if_true,read_put_other]
        exact spD
      · simp (disch := decide) only [t,k,g,d,b,a,q,jumped,doneReg,staged,if_true,read_put_other,restoreStoreReg]
        exact conn
      · simp (disch := decide) only [t,k,g,jumped,doneReg,staged,if_true,read_put_other,read_put]
      · simp (disch := decide) only [t,k,jumped,doneReg,staged,if_true,read_put_other,read_put]

end Quic.IdleReset.RISCV64

import Models.QuicDetectLossRISCV64
import Proofs.QuicCloseTimerRISCV64SuffixSteps
import Proofs.QuicDetectLossArithmetic

noncomputable section

namespace Quic.DetectLoss.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (decodeRegister executeBranch branchCond pauseEnabled)
open Expected (MachineEvent Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def pendingAddWord : BitVec 32 := halfword 290 ++ halfword 288
def pendingBranchWord : BitVec 32 := halfword 294 ++ halfword 292

private theorem pendingWords :
    pendingAddWord = 0x01438e33#32 ∧ pendingBranchWord = 0xfa7e60e3#32 := by
  decide +kernel

private def addInstr : instruction := .RTYPE (.Regidx 20, .Regidx 7, .Regidx 28, .ADD)
private def branchInstr : instruction := .BTYPE (-96, .Regidx 7, .Regidx 28, .BLTU)

private def addStage (base : Word) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (base + 292)

private def added (base : Word) (s : RAMMachine) (sum : Word) : RAMMachine :=
  put (put (addStage base s) .x28 sum) .PC (base + 292)

private def branchStage (base : Word) (s : RAMMachine) (sum : Word) : RAMMachine :=
  put (added base s sum) .nextPC (base + 296)

private theorem observesAdd (base : Word) (s : RAMMachine) (pc : s.regs.get? .PC = some (base + 288))
    (aligned : (base + 288).toNat % 4 = 0) :
    observe base s = some [.fetch (base + 288) 4] := by
  unfold observe
  rw [pc]
  have d : ((base + 288) - base).toNat = 288 := by
    rw [show (base + 288) - base = 288#64 by bv_omega]
    rfl
  simp only [bind, Option.bind, d, aligned, if_true]
  rfl

private theorem observesBranch (base : Word) (s : RAMMachine) (pc : s.regs.get? .PC = some (base + 292))
    (aligned : (base + 292).toNat % 4 = 0) :
    observe base s = some [.fetch (base + 292) 4] := by
  unfold observe
  rw [pc]
  have d : ((base + 292) - base).toNat = 292 := by
    rw [show (base + 292) - base = 292#64 by bv_omega]
    rfl
  simp only [bind, Option.bind, d, aligned, if_true]
  rfl

/-- The linked Linux RV64GC pending-deadline guard. The two fetch grants bind
the instruction words to ordinary executable RAM at these exact PCs. -/
theorem pending_guard (base : Word) (s : RAMMachine) (sent delay : Word)
    (pc : s.regs.get? .PC = some (base + 288))
    (sentReg : s.regs.get? .x7 = some sent)
    (delayReg : s.regs.get? .x20 = some delay)
    (addAlignment : (base + 288).toNat % 4 = 0)
    (branchAlignment : (base + 292).toNat % 4 = 0)
    (targetAlignment : Sail.BitVec.access (base + 196) 0 = 0#1)
    (addFetch : (fetch ()).run s = .ok (.F_Base pendingAddWord) s)
    (branchFetch : (fetch ()).run (added base s (sent + delay)) =
      .ok (.F_Base pendingBranchWord) (added base s (sent + delay)))
    (addLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (branchLanding : (currentlyEnabled .Ext_Zicfilp).run (added base s (sent + delay)) =
      .ok false (added base s (sent + delay)))
    (compressed : (currentlyEnabled .Ext_Zca).run (branchStage base s (sent + delay)) =
      .ok true (branchStage base s (sent + delay))) :
    ∃ t, Fetched base s [.fetch (base + 288) 4, .fetch (base + 292) 4] t ∧
      t.regs.get? .PC = some (if (sent + delay).toNat < sent.toNat then base + 196 else base + 296) ∧
      t.regs.get? .x28 = some (sent + delay) ∧ t.mem = s.mem := by
  let sum := sent + delay
  let afterAdd := added base s sum
  let staged := branchStage base s sum
  let jump := sum.toNat < sent.toNat
  let next := if jump then base + 196 else base + 296
  let afterBranch := if jump then put staged .nextPC (base + 196) else staged
  let t := put afterBranch .PC next
  have dAdd : (encdec_backwards pendingAddWord).run s = .ok addInstr s := by
    rw [pendingWords.1]
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, addLanding, ↓reduceIte]
    rfl
  have noLanding : (currentlyEnabled .Ext_Zicfilp).run afterAdd = .ok false afterAdd := branchLanding
  have dBranch : (encdec_backwards pendingBranchWord).run afterAdd = .ok branchInstr afterAdd := by
    rw [pendingWords.2]
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, noLanding, ↓reduceIte]
    rfl
  have stagedSent : (addStage base s).regs.get? .x7 = some sent :=
    (read_put_other _ _ _ _ (by decide : Register.x7 ≠ .nextPC)).trans sentReg
  have stagedDelay : (addStage base s).regs.get? .x20 = some delay :=
    (read_put_other _ _ _ _ (by decide : Register.x20 ≠ .nextPC)).trans delayReg
  have rSent : (rX_bits (.Regidx 7)).run (addStage base s) = .ok sent (addStage base s) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read _ .x7 _ stagedSent
  have rDelay : (rX_bits (.Regidx 20)).run (addStage base s) = .ok delay (addStage base s) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read _ .x20 _ stagedDelay
  have addEffect : (execute addInstr).run (addStage base s) =
      .ok (.Retire_Success ()) (put (addStage base s) .x28 sum) := by
    change (execute_RTYPE (.Regidx 20) (.Regidx 7) (.Regidx 28) .ADD).run _ = _
    simp only [execute_RTYPE, run_bind, rSent, rDelay]
    rfl
  have nextAdd : (put (addStage base s) .x28 sum).regs.get? .nextPC = some (base + 292) :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x28)).trans (read_put _ _ _)
  have addPC : base + 288 + 4#64 = base + 292 := by bv_omega
  have stepAdd : (retireFetched execute).run s = .ok true afterAdd := by
    apply retire_base execute pendingAddWord addInstr (base + 288) (base + 292) pc addFetch dAdd
    · rw [addPC]
      exact addEffect
    · exact nextAdd
  have afterPC : afterAdd.regs.get? .PC = some (base + 292) := read_put _ _ _
  have stagedPC : staged.regs.get? .PC = some (base + 292) :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans afterPC
  have cmpLeft : staged.regs.get? .x28 = some sum := by
    simp (disch := decide) only [staged, branchStage, added, read_put_other, read_put]
  have cmpRight : staged.regs.get? .x7 = some sent := by
    simpa (disch := decide) only [staged, branchStage, added, read_put_other] using stagedSent
  have rLeft : (rX_bits (.Regidx 28)).run staged = .ok sum staged := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x28 _ cmpLeft
  have rRight : (rX_bits (.Regidx 7)).run staged = .ok sent staged := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x7 _ cmpRight
  have target : base + 292 + sign_extend (m := 64) (-96 : BitVec 13) = base + 196 := by
    change base + 292 + (-96#64) = base + 196
    bv_omega
  have condition : branchCond sum sent .BLTU = decide jump := rfl
  have branchEffect : (execute branchInstr).run staged = .ok (.Retire_Success ()) afterBranch := by
    change (execute_BTYPE (-96) (.Regidx 7) (.Regidx 28) .BLTU).run staged = _
    have effect := executeBranch staged (base + 292) (-96) (.Regidx 28) (.Regidx 7)
      sum sent stagedPC rLeft rRight (target.symm ▸ targetAlignment) compressed .BLTU
      (Or.inr (Or.inl rfl))
    rw [target, condition] at effect
    unfold afterBranch
    by_cases h : jump
    · simpa only [h, if_true, decide_true] using effect
    · simpa only [h, if_false, decide_false, Bool.false_eq_true] using effect
  have nextBranch : afterBranch.regs.get? .nextPC = some next := by
    unfold afterBranch next
    split <;> exact read_put _ _ _
  have branchPC : base + 292 + 4#64 = base + 296 := by bv_omega
  have stepBranch : (retireFetched execute).run afterAdd = .ok true t := by
    apply retire_base execute pendingBranchWord branchInstr (base + 292) next
      afterPC branchFetch dBranch
    · rw [branchPC]
      exact branchEffect
    · exact nextBranch
  refine ⟨t, .next (observesAdd base s pc addAlignment) stepAdd
    (.next (observesBranch base afterAdd afterPC branchAlignment) stepBranch (.done t)),
    read_put _ _ _, ?_, ?_⟩
  · unfold t afterBranch
    split <;> simp (disch := decide) only [read_put_other, staged, branchStage, added, read_put] <;> rfl
  · unfold t afterBranch
    split <;> rfl

end Quic.DetectLoss.RISCV64

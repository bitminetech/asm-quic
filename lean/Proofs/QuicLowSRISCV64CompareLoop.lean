import Proofs.QuicLowSRISCV64Run

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem compareRun {l s c} (h : Loaded l s) (remaining i : Nat) (sum : i + remaining = 32)
    {t : RAMMachine} (start : AtCompare l s t c i) :
    ∃ u, Executes (compareTrace (key l s) c i remaining) t u ∧
      u.regs.get? .PC = some (address l.actualEntry (c.endpoint (compareResult (key l s) c i remaining))) ∧
      u.regs.get? .x10 = some s.buffer ∧
      u.regs.get? .x11 = some (address l.actualEntry (halfOffset + c.strength)) ∧
      u.regs.get? .x5 = some 32 ∧ ProtectedFrame fullRAM s.machine u := by
  induction remaining generalizing i t with
  | zero =>
    have atEnd : i = 32 := by omega
    let p := address l.actualEntry c.equal
    refine ⟨setPCs t p, ?_, atSetPCs _ _, ?_, ?_, ?_, frame_trans start.frame (frameSetPCs _ _ _)⟩
    · simpa only [compareTrace, key, atEnd, if_true] using compareBoundsBranch h start (by omega)
    · exact (regSetPCs t p .x10 (by decide) (by decide)).trans start.buf
    · exact (regSetPCs t p .x11 (by decide) (by decide)).trans start.table
    · exact (regSetPCs t p .x5 (by decide) (by decide)).trans start.size
  | succ rem ih =>
    obtain ⟨u, f, buf, tab, size, body⟩ := compareLoopRound h (by omega) start
    let p := key l s
    let b := p.bytes.toList[i]!.toBitVec
    let d := c.table i
    change if d.ult b then _ else if b.ult d then _ else _ at body
    have tr : compareTrace p c i (rem + 1) =
        if d.ult b then cmpEvents p c i else
        if b.ult d then cmpEvents p c i ++ [event p.entry (c.head+24)] else
        cmpEvents p c i ++ cmpMore p c ++ compareTrace p c (i + 1) rem := rfl
    have result : compareResult p c i (rem + 1) =
        if d.ult b then .gt else if b.ult d then .lt else compareResult p c (i+1) rem := rfl
    by_cases hg : d.ult b = true
    · rw [if_pos hg] at body
      refine ⟨u, ?_, ?_, buf, tab, size, f⟩
      · rw [tr, if_pos hg]
        exact body.1
      · rw [result, if_pos hg]
        exact body.2
    · rw [if_neg hg] at body
      by_cases hl : b.ult d = true
      · rw [if_pos hl] at body
        refine ⟨u, ?_, ?_, buf, tab, size, f⟩
        · rw [tr, if_neg hg, if_pos hl]
          exact body.1
        · rw [result, if_neg hg, if_pos hl]
          exact body.2
      · rw [if_neg hl] at body
        obtain ⟨v, rest, pc, buf', tab', size', f'⟩ := ih (i + 1) (by omega) body.2
        refine ⟨v, ?_, ?_, buf', tab', size', f'⟩
        · rw [tr, if_neg hg, if_neg hl]
          exact body.1.append rest
        · rw [result, if_neg hg, if_neg hl]
          exact pc



end Quic.LowS.RISCV64

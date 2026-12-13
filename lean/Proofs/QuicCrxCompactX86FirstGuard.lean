import Proofs.QuicCrxCompactX86Compare
import Proofs.QuicCrxCompactX86Test

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem frameTrans {s t u : State} (h : frame s t) (g : frame t u) : frame s u := by
  let masked (a b : Cpu) := {b with
    regs := {b.regs with
      rax := a.regs.rax, rcx := a.regs.rcx, rdx := a.regs.rdx, rsp := a.regs.rsp
      r8 := a.regs.r8, r9 := a.regs.r9, r10 := a.regs.r10, r11 := a.regs.r11}
    rip := a.rip, flags := a.flags, mem := a.mem, oracle := a.oracle}
  have first : masked s.cpu t.cpu = s.cpu := h.1
  have second : masked t.cpu u.cpu = t.cpu := g.1
  have same := congrArg (masked s.cpu) second
  refine ⟨same.trans first, g.2.1.trans h.2.1, ?_⟩
  have state := congrArg (fun v : State => {v with cpu := s.cpu}) g.2.2
  exact state.trans h.2.2

def firstGuardTrace (base : Word) (taken first : Word) : List Observation :=
  [idle base 61 3, idle base 64 2] ++
    if taken = 0#64 then []
    else [idle base 66 3, idle base 69 6] ++
      if first ≠ 0#64 then [] else [idle base 75 3, idle base 78 6]

theorem firstGuard {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 61) :
    ∃ t, Chain ((machine os).step l) u
      (firstGuardTrace l.actualEntry u.cpu.regs.r9 u.cpu.regs.r11) t ∧
      t.cpu.rip = offset l.actualEntry
        (if u.cpu.regs.r9 = 0#64 ∨
          (u.cpu.regs.r11 = 0#64 ∧ u.cpu.regs.r9.toNat ≤ u.cpu.regs.rdx.toNat)
          then 84 else 324) ∧
      t.cpu.regs = u.cpu.regs ∧ t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  have target (i j : Nat) (d : Val) (k : Nat)
      (h : BitVec.ofNat 64 (i+j) + d = BitVec.ofNat 64 k) :
      offset (offset base i) j + d = offset base k := by
    rw [offsetAdd]
    simp only [offset, BitVec.add_assoc, h]
  obtain ⟨a, aRun, aPC, aRegs, aMem, aLive, aFrame⟩ :=
    fetchedTestBranch entry live image ⟨13, by decide⟩ ⟨14, by decide⟩ .r9 3 2 false 18
      rfl rfl pc rfl 84 (target 64 2 18 84 rfl) (by decide)
  have pcA : a.cpu.rip = (if u.cpu.regs.r9 = 0#64 then offset base 84 else offset base 66) := by
    change a.cpu.rip = _
    simpa [rows, Regs.get, base, Nat.reduceAdd, Fin.val_mk, List.getElem_cons_succ] using aPC
  by_cases zero : u.cpu.regs.r9 = 0#64
  · refine ⟨a, ?_, ?_, aRegs, aMem, aLive, aFrame⟩
    · simpa only [firstGuardTrace, if_pos zero, List.append_nil] using aRun
    · simpa [zero, base] using pcA
  have imageA : Image base a := by
    intro z
    rw [aMem, show a.executable = u.executable from by have h := congrArg State.executable aFrame.2.2; exact h]
    exact image z
  obtain ⟨b, bRun, bPC, bRegs, bMem, bLive, bFrame⟩ :=
    fetchedTestBranch entry aLive imageA ⟨15, by decide⟩ ⟨16, by decide⟩ .r11 3 6 true 249
      rfl rfl (by simpa [zero] using pcA) rfl 324 (target 69 6 249 324 rfl) (by decide)
  have pcB : b.cpu.rip = (if u.cpu.regs.r11 ≠ 0#64 then offset base 324 else offset base 75) := by
    simpa [rows, Regs.get, base, aRegs, Nat.reduceAdd, Fin.val_mk, List.getElem_cons_succ] using bPC
  by_cases first : u.cpu.regs.r11 = 0#64
  · have imageB : Image base b := by
      intro z
      rw [bMem, show b.executable = a.executable from by have h := congrArg State.executable bFrame.2.2; exact h]
      exact imageA z
    obtain ⟨t, tRun, tPC, tRegs, tMem, tLive, tFrame⟩ :=
      fetchedCompareBranch entry bLive imageB ⟨17, by decide⟩ ⟨18, by decide⟩ .r9 (.reg .rdx)
        3 6 .a 240 rfl rfl (by simpa [first] using pcB) rfl 324 (target 78 6 240 324 rfl) (by decide)
    refine ⟨t, ?_, ?_, tRegs.trans (bRegs.trans aRegs), tMem.trans (bMem.trans aMem), tLive,
      frameTrans aFrame (frameTrans bFrame tFrame)⟩
    · simpa only [firstGuardTrace, if_neg zero, first, not_true_eq_false, if_false] using
        chainAppend aRun (chainAppend bRun tRun)
    · have site : rows[(⟨18, by decide⟩ : Fin rows.length)].1 + 6 = 84 := rfl
      rw [tPC, cmpAbove, site]
      change (if decide (b.cpu.regs.rdx.toNat < b.cpu.regs.r9.toNat)
        then offset base 324 else offset base 84) = _
      rw [bRegs, aRegs]
      by_cases good : u.cpu.regs.r9.toNat ≤ u.cpu.regs.rdx.toNat
      · simp [zero, first, good, Nat.not_lt.mpr good, base]
      · simp [zero, first, good, Nat.lt_of_not_ge good, base]
  · refine ⟨b, ?_, ?_, bRegs.trans aRegs, bMem.trans aMem, bLive, frameTrans aFrame bFrame⟩
    · simpa only [firstGuardTrace, if_neg zero, if_pos first, List.append_nil] using chainAppend aRun bRun
    · simp [zero, first, pcB, base]

end Quic.CrxCompact.X86_64

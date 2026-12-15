import Expected.QuicSetLossTimerRFCX86_64LossGate
import Proofs.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)
set_option linter.unusedSimpArgs false

set_option maxRecDepth 4096

private theorem nearTaken (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc cc disp, 6⟩ s = {s with rip := s.rip + 6#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem nearSkipped (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 6⟩ s = {s with rip := s.rip + 6#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

theorem loss_gate_equal : LossGateExpected := by
  intro base s live pc imageS target
  let state := s.mem.readSize .q (s.regs.rbx + 8)
  let a : Cpu := {s with rip := base + 82, flags := Flags.sub .q s.regs.r12 unset s.flags}
  let b : Cpu := {a with rip := base + 88}
  let c : Cpu := {b with rip := base + 93, flags := Flags.sub .q state 3 b.flags}
  let d : Cpu := {c with rip := base + 99}
  let t0 : Cpu := {a with rip := base + 422}
  let t1 : Cpu := {c with rip := base + 422}
  let i0 : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  let i1 : Instr := ⟨.jcc .ne 334, 6⟩
  let i2 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
  let i3 : Instr := ⟨.jcc .ae 323, 6⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have ha : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
    rfl
  have hc : step i2 b = c := by
    simp [i2, a, b, c, state, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc]
  have eqFlag : a.flags.zf = (s.regs.r12 == unset) := zeroFlag _ _ _
  have carryFlag : c.flags.cf = decide (state.toNat < 3) := by
    simp [c, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, ones]
  have pc0 : a.rip + 6#64 + 334 = base + 422 := by
    simp only [a, BitVec.add_assoc]
    rfl
  have pc1 : c.rip + 6#64 + 323 = base + 422 := by
    simp only [c, BitVec.add_assoc]
    rfl
  have f0 := fetchOffset base s 78 i0 (by decide) pc imageS (by decide)
  have f1 := fetchOffset base a 82 i1 (by decide) rfl imageS (by decide)
  have f2 := fetchOffset base b 88 i2 (by decide) rfl imageS (by decide)
  have f3 := fetchOffset base c 93 i3 (by decide) rfl imageS (by decide)
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  by_cases hasLoss : s.regs.r12 ≠ unset
  · have cond : Cc.eval .ne a.flags = true := by simp [Cc.eval, eqFlag, hasLoss]
    have hit : step i1 a = t0 := by
      refine (nearTaken a .ne 334 live cond (by rw [pc0]; exact target)).trans ?_
      rw [pc0]
    have run := one s a t0 i0 live f0 ha <| one a t0 t0 i1 live f1 hit (.done t0)
    have early : earlyCommit s := Or.inl hasLoss
    refine ⟨t0, ?_, by simp [t0, early], live, rfl, rfl, rfl⟩
    simpa [lossGateTrace, hasLoss, observe, Quic.PTOPeriod.X86_64.observe, i0, i1, a, pc] using run
  · have cond : Cc.eval .ne a.flags = false := by simp [Cc.eval, eqFlag, Classical.not_not.mp hasLoss]
    have skip : step i1 a = b := by
      refine (nearSkipped a .ne 334 live cond).trans ?_
      simp only [a, b, BitVec.add_assoc]
      rfl
    by_cases closing : 3 ≤ state.toNat
    · have cond' : Cc.eval .ae c.flags = true := by simp [Cc.eval, carryFlag, Nat.not_lt.mpr closing]
      have hit : step i3 c = t1 := by
        refine (nearTaken c .ae 323 live cond' (by rw [pc1]; exact target)).trans ?_
        rw [pc1]
      have run := one s a t1 i0 live f0 ha <| one a b t1 i1 live f1 skip <|
        one b c t1 i2 live f2 hc <| one c t1 t1 i3 live f3 hit (.done t1)
      have early : earlyCommit s := Or.inr closing
      refine ⟨t1, ?_, by simp [t1, early], live, rfl, rfl, rfl⟩
      simpa [lossGateTrace, hasLoss, observe, Quic.PTOPeriod.X86_64.observe,
        Ea.addr, Ea.offset, Regs.get, i0, i1, i2, i3, a, b, c, pc] using run
    · have cond' : Cc.eval .ae c.flags = false := by simp [Cc.eval, carryFlag, Nat.lt_of_not_ge closing]
      have skip' : step i3 c = d := by
        refine (nearSkipped c .ae 323 live cond').trans ?_
        simp only [c, d, BitVec.add_assoc]
        rfl
      have run := one s a d i0 live f0 ha <| one a b d i1 live f1 skip <|
        one b c d i2 live f2 hc <| one c d d i3 live f3 skip' (.done d)
      have late : ¬earlyCommit s := fun h => h.elim hasLoss closing
      refine ⟨d, ?_, by simp [d, late], live, rfl, rfl, rfl⟩
      simpa [lossGateTrace, hasLoss, observe, Quic.PTOPeriod.X86_64.observe,
        Ea.addr, Ea.offset, Regs.get, i0, i1, i2, i3, a, b, c, pc] using run

end Quic.SetLossTimer.RFC9002.X86_64

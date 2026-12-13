import Proofs.QuicCrxCompactX86Scalar

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def testInstr (r : GPR) (n : Nat) : Instr := ⟨.bin .test .q (.reg r) (.reg r), n⟩

def testAt (s : State) (r : GPR) (n : Nat) : State :=
  {s with cpu := X86.step (testInstr r n) s.cpu}

theorem testAtCore (s : State) (r : GPR) (n : Nat) (live : s.cpu.ms = none) :
    {(testAt s r n).cpu with rip := s.cpu.rip, flags := s.cpu.flags, oracle := s.cpu.oracle} = s.cpu := by
  simp [testAt, testInstr, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    Operand.isMem, wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  cases h : s.cpu
  simp_all

theorem testAtPC (s : State) (r : GPR) (n : Nat) (live : s.cpu.ms = none) :
    (testAt s r n).cpu.rip = offset s.cpu.rip n := by
  simp [testAt, testInstr, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    Operand.isMem, wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, offset]

theorem testAtZero (s : State) (r : GPR) (n : Nat) (live : s.cpu.ms = none) :
    Cc.eval .e (testAt s r n).cpu.flags = decide (s.cpu.regs.get r = 0#64) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [testAt, testInstr, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
    wellFormed2, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, mask]
  simp [BEq.beq]

theorem testAtNonzero (s : State) (r : GPR) (n : Nat) (live : s.cpu.ms = none) :
    Cc.eval .ne (testAt s r n).cpu.flags = decide (s.cpu.regs.get r ≠ 0#64) := by
  have h := testAtZero s r n live
  change (testAt s r n).cpu.flags.zf = _ at h
  simp [Cc.eval, h]

theorem testAtDF (s : State) (r : GPR) (n : Nat) (live : s.cpu.ms = none) :
    (testAt s r n).cpu.flags.df = s.cpu.flags.df := by
  simp [testAt, testInstr, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
    wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]

theorem fetchedTestBranch {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j k : Fin rows.length) (r : GPR) (n m : Nat) (nonzero : Bool) (delta : Val)
    (testRow : rows[j].2.2 = testInstr r n)
    (branchRow : rows[k].2.2 = ⟨.jcc (if nonzero then .ne else .e) delta, m⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (branchPC : rows[j].1 + n = rows[k].1)
    (take : Nat) (target : offset (offset l.actualEntry rows[k].1) m + delta = offset l.actualEntry take)
    (within : take ≤ x86Bytes.length) :
    ∃ t,
      Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n, idle l.actualEntry rows[k].1 m] t ∧
      t.cpu.rip = (if (decide (u.cpu.regs.get r ≠ 0#64)) = nonzero
        then offset l.actualEntry take else offset l.actualEntry (rows[k].1 + m)) ∧
      t.cpu.regs = u.cpu.regs ∧ t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let a := testAt u r n
  let cc := if nonzero then Cc.ne else Cc.e
  let takeIt := decide (u.cpu.regs.get r ≠ 0#64) == nonzero
  let t := withPC a (if takeIt then offset base take else offset base (rows[k].1 + m))
  have core := testAtCore u r n live
  have aPC : a.cpu.rip = offset base rows[k].1 := by
    rw [show a.cpu.rip = offset u.cpu.rip n from testAtPC u r n live, pc, offsetAdd, branchPC]
  have aMem : a.cpu.mem = u.cpu.mem := by
    have h := congrArg Cpu.mem core
    exact h
  have aRegs : a.cpu.regs = u.cpu.regs := by
    have h := congrArg Cpu.regs core
    exact h
  have aLive : a.cpu.ms = none := (congrArg Cpu.ms core).trans live
  have aImage : Image base a := by
    intro z
    rw [aMem]
    exact image z
  have condition : Cc.eval cc a.cpu.flags = takeIt := by
    cases nonzero
    · simp [cc, takeIt, a, testAtZero _ _ _ live]
    · simp [cc, takeIt, a, testAtNonzero _ _ _ live]
  have tStep : X86.step rows[k].2.2 a.cpu = t.cpu := by
    rw [branchRow]
    change X86.step ⟨.jcc cc delta, m⟩ a.cpu = t.cpu
    have safe : canonical (offset a.cpu.rip m + delta) = true := by
      rw [aPC, target]
      exact entry.1.canonicalCode _ within
    rw [stepBranch cc delta a m aLive (fun _ => safe), condition, aPC, target, offsetAdd]
  have first := atStep (base := base) (stop := resume l) (s := u) (t := a) j image live pc
    (bodyAway entry j) (o := idle base rows[j].1 n)
    (by rw [testRow]; simp [testInstr, observe, idle, pc, base])
    (by rw [testRow]; rfl) rfl
  have second := atStep (base := base) (stop := resume l) (s := a) (t := t) k aImage aLive aPC
    (bodyAway entry k) (o := idle base rows[k].1 m)
    (by rw [branchRow]; simp [observe, idle, aPC]) tStep rfl
  refine ⟨t, chainAppend first second, ?_, aRegs, aMem, aLive,
    ?_, testAtDF u r n live, rfl⟩
  · simp [t, withPC, takeIt, base]
  · let reset (c : Cpu) := {c with
      regs := u.cpu.regs, rip := u.cpu.rip, flags := u.cpu.flags, mem := u.cpu.mem, oracle := u.cpu.oracle}
    have h := congrArg reset core
    have id : reset u.cpu = u.cpu := by unfold reset; cases u.cpu; rfl
    have original : reset a.cpu = u.cpu := h.trans id
    dsimp only [t, withPC]
    rw [aRegs]
    exact original

end Quic.CrxCompact.X86_64

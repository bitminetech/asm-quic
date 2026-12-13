import Proofs.QuicCrxCompactX86Return

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def scanStartTrace (base : Word) : List Observation :=
  [idle base 31 2, idle base 33 3, idle base 36 2]

theorem scanStart {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 31) :
    ∃ t, Chain ((machine os).step l) u (scanStartTrace l.actualEntry) t ∧
      t.cpu.rip = offset l.actualEntry (if u.cpu.regs.r8 = 0 then 122 else 38) ∧
      t.cpu.regs = {u.cpu.regs with rdx := 0} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let zero : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  let test : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  let a : State := {u with cpu := X86.step zero u.cpu}
  let b : State := {a with cpu := X86.step test a.cpu}
  let t := withPC b (offset base (if u.cpu.regs.r8 = 0 then 122 else 38))
  have aRegs : a.cpu.regs = {u.cpu.regs with rdx := 0} := by
    simp [a, zero, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
      Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      Flags.logic, Flags.fromResult, Cpu.undefBit]
  have aPC : a.cpu.rip = offset base 33 := by
    simp [a, zero, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
      Operand.isMem, wellFormed2, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, pc, base, offset, BitVec.add_assoc]
  have aCore : {a.cpu with regs := u.cpu.regs, rip := u.cpu.rip, flags := u.cpu.flags, oracle := u.cpu.oracle} = u.cpu := by
    simp [a, zero, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
      Operand.isMem, wellFormed2, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    cases h : u.cpu
    simp_all
  have aLive : a.cpu.ms = none := (congrArg Cpu.ms aCore).trans live
  have aMem : a.cpu.mem = u.cpu.mem := by have h := congrArg Cpu.mem aCore; exact h
  have aDF : a.cpu.flags.df = u.cpu.flags.df := by
    simp [a, zero, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.logic,
      Flags.fromResult, Cpu.undefBit]
  have bPC : b.cpu.rip = offset base 36 := by
    simp [b, test, X86.step, Cpu.stopped, aLive, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, aPC, offset, BitVec.add_assoc]
  have bCore : {b.cpu with rip := a.cpu.rip, flags := a.cpu.flags, oracle := a.cpu.oracle} = a.cpu := by
    simp [b, test, X86.step, Cpu.stopped, aLive, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    cases h : a.cpu
    simp_all
  have bLive : b.cpu.ms = none := (congrArg Cpu.ms bCore).trans aLive
  have bMem : b.cpu.mem = u.cpu.mem := (congrArg Cpu.mem bCore).trans aMem
  have bDF : b.cpu.flags.df = u.cpu.flags.df := by
    simpa [b, test, X86.step, Cpu.stopped, aLive, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult] using aDF
  have condition : Cc.eval .e b.cpu.flags = decide (u.cpu.regs.r8 = 0) := by
    simp [b, test, X86.step, Cpu.stopped, aLive, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
      show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes, aRegs]
    cases h : u.cpu.regs.r8 <;> simp [BEq.beq]
  have target : offset b.cpu.rip 2 + 84 = offset base 122 := by
    rw [bPC]
    simp [offset, BitVec.add_assoc]
  have branch : X86.step ⟨.jcc .e 84, 2⟩ b.cpu = t.cpu := by
    rw [stepBranch .e 84 b 2 bLive (fun _ => target ▸ entry.1.canonicalCode 122 (by decide))]
    rw [condition, target, bPC]
    by_cases empty : u.cpu.regs.r8 = 0#64 <;> simp [t, empty, offset, BitVec.add_assoc]
  have imageOf : ∀ v : State, v.cpu.mem = u.cpu.mem → v.executable = u.executable → Image base v := by
    intro v hm he j
    rw [hm, he]
    exact image j
  have e0 := atStep (s := u) (t := a) ⟨5, by decide⟩ image live pc (bodyAway entry _)
    (o := idle base 31 2) (by change observe zero u.cpu = _; simp [zero, observe, idle, pc, base]) rfl rfl
  have e1 := atStep (s := a) (t := b) ⟨6, by decide⟩ (imageOf a aMem rfl) aLive aPC (bodyAway entry _)
    (o := idle base 33 3) (by change observe test a.cpu = _; simp [test, observe, idle, aPC]) rfl rfl
  have e2 := atStep (s := b) (t := t) ⟨7, by decide⟩ (imageOf b bMem rfl) bLive bPC (bodyAway entry _)
    (o := idle base 36 2) (by change observe ⟨.jcc .e 84, 2⟩ b.cpu = _; simp [observe, idle, bPC]) branch rfl
  have regs := (congrArg Cpu.regs bCore).trans aRegs
  refine ⟨t, chainAppend e0 (chainAppend e1 e2), rfl, regs, bMem, bLive, ?_⟩
  refine ⟨?_, bDF, rfl⟩
  change {b.cpu with
    regs := {b.cpu.regs with
      rax := u.cpu.regs.rax, rcx := u.cpu.regs.rcx, rdx := u.cpu.regs.rdx
      r8 := u.cpu.regs.r8, r9 := u.cpu.regs.r9, r10 := u.cpu.regs.r10, r11 := u.cpu.regs.r11
      rsp := u.cpu.regs.rsp}
    rip := u.cpu.rip, flags := u.cpu.flags, mem := u.cpu.mem, oracle := u.cpu.oracle} = _
  rw [regs]
  let reset (c : Cpu) := {c with
    regs := u.cpu.regs, rip := u.cpu.rip, flags := u.cpu.flags, mem := u.cpu.mem, oracle := u.cpu.oracle}
  have ea := congrArg reset aCore
  have eb := congrArg reset bCore
  have id : reset u.cpu = u.cpu := by unfold reset; cases u.cpu; rfl
  exact eb.trans (ea.trans id)

end Quic.CrxCompact.X86_64

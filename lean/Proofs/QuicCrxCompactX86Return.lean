import Proofs.QuicCrxCompactX86Head

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

inductive ReturnPath where
  | success
  | shortage
  | malformed

def ReturnPath.status : ReturnPath → Word
  | .success => 0
  | .shortage => 1
  | .malformed => 2

def ReturnPath.index : ReturnPath → Nat
  | .success => 81
  | .shortage => 77
  | .malformed => 79

private theorem firstIndex (path : ReturnPath) : path.index < rows.length := by
  cases path <;> decide

private theorem secondIndex (path : ReturnPath) : path.index + 1 < rows.length := by
  cases path <;> decide

def ReturnPath.first (path : ReturnPath) : Fin rows.length := ⟨path.index, firstIndex path⟩

def ReturnPath.second (path : ReturnPath) : Fin rows.length := ⟨path.index + 1, secondIndex path⟩

private def statusInstr : ReturnPath → Instr
  | .success => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | .shortage => ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | .malformed => ⟨.mov .d (.reg .rax) (.imm 2), 5⟩

private def statusOffset : ReturnPath → Nat
  | .success => 330
  | .shortage => 318
  | .malformed => 324

private theorem statusDecode (path : ReturnPath) : rows[path.first].2.2 = statusInstr path := by
  cases path <;> rfl

private theorem statusSite (path : ReturnPath) : rows[path.first].1 = statusOffset path := by
  cases path <;> rfl

private theorem retSite (path : ReturnPath) :
    rows[path.second].1 = statusOffset path + (statusInstr path).len := by
  cases path <;> rfl

def returnTrace (base sp : Word) (path : ReturnPath) : List Observation :=
  [idle base rows[path.first].1 rows[path.first].2.2.len, readAt base rows[path.second].1 1 sp 8]

theorem returnStep {os : OS} {l : Load os.profile} {s u : State} (path : ReturnPath)
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u)
    (pc : u.cpu.rip = offset l.actualEntry rows[path.first].1)
    (link : u.cpu.mem.readSize .q u.cpu.regs.rsp = resume l) :
    ∃ t, Chain ((machine os).step l) u (returnTrace l.actualEntry u.cpu.regs.rsp path) t ∧
      (machine os).complete l t ∧ (machine os).abi l u t ∧
      t.cpu.regs.rax = path.status ∧ t.cpu.mem = u.cpu.mem := by
  let a : State := {u with cpu := X86.step rows[path.first].2.2 u.cpu}
  let t : State := {a with cpu := {a.cpu with
    rip := resume l
    regs := {a.cpu.regs with rsp := offset u.cpu.regs.rsp 8}}}
  have aeq : a.cpu.regs = {u.cpu.regs with rax := path.status} ∧
      a.cpu.rip = offset l.actualEntry rows[path.second].1 ∧
      a.cpu.mem = u.cpu.mem ∧ a.cpu.ms = none ∧ frame u a := by
    have loc := pc
    rw [statusSite] at loc
    dsimp only [a]
    rw [statusDecode, retSite]
    cases path <;>
      simp [statusInstr, statusOffset, ReturnPath.status, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
        wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
        loc, offset, BitVec.add_assoc, frame, Flags.logic, Flags.fromResult, Cpu.undefBit]
    all_goals simp [offset, statusOffset] at loc; rw [← loc]; cases hu : u.cpu; simp_all
  have aimg : Image l.actualEntry a := by
    intro j
    rw [aeq.2.2.1]
    exact image j
  have ret : rows[path.second].2.2 = ⟨.ret, 1⟩ := by cases path <;> rfl
  have aLink : a.cpu.mem.readSize .q a.cpu.regs.rsp = resume l := by
    rw [aeq.1, aeq.2.2.1]
    exact link
  have theReturn : X86.step rows[path.second].2.2 a.cpu = t.cpu := by
    rw [ret]
    have sp : a.cpu.regs.rsp = u.cpu.regs.rsp := by rw [aeq.1]
    have stackRead : a.cpu.mem.readSize .q u.cpu.regs.rsp = resume l := sp ▸ aLink
    simp [X86.step, Cpu.stopped, aeq.2.2.2.1, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
      Regs.get, Regs.set, Value.writeView, aLink, stackRead, entry.1.returnCanonical, sp, t, offset]
  have first := atStep (s := u) (t := a) path.first image live pc (bodyAway entry _)
    (o := idle l.actualEntry rows[path.first].1 rows[path.first].2.2.len)
    (by rw [statusDecode, statusSite]; cases path <;> (simp [observe, idle, pc, statusInstr] <;> rfl)) rfl rfl
  have second := atStep (s := a) (t := t) path.second aimg aeq.2.2.2.1 aeq.2.1 (bodyAway entry _)
    (o := readAt l.actualEntry rows[path.second].1 1 u.cpu.regs.rsp 8)
    (by rw [ret]; simp [observe, readAt, aeq.2.1, aeq.1]) theReturn rfl
  refine ⟨t, chainAppend first second, rfl, ⟨rfl, aeq.2.2.2.1, rfl, ?_⟩, ?_, aeq.2.2.1⟩
  · exact aeq.2.2.2.2
  · change a.cpu.regs.rax = path.status
    rw [aeq.1]

end Quic.CrxCompact.X86_64

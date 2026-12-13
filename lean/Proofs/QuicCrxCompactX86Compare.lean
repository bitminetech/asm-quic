import Proofs.QuicCrxCompactX86Scalar

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

inductive Source where
  | reg (r : GPR)
  | imm (v : Val)

def Source.operand : Source → Operand
  | .reg r => .reg r
  | .imm v => .imm v

def Source.read (s : State) : Source → Val
  | .reg r => s.cpu.regs.get r
  | .imm v => v

theorem fetchedCompareBranch {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j k : Fin rows.length) (left : GPR) (right : Source) (n m : Nat) (cc : Cc) (delta : Val)
    (compareRow : rows[j].2.2 = ⟨.bin .cmp .q (.reg left) right.operand, n⟩)
    (branchRow : rows[k].2.2 = ⟨.jcc cc delta, m⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (branchPC : rows[j].1 + n = rows[k].1)
    (take : Nat) (target : offset (offset l.actualEntry rows[k].1) m + delta = offset l.actualEntry take)
    (within : take ≤ x86Bytes.length) :
    ∃ t,
      Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n, idle l.actualEntry rows[k].1 m] t ∧
      t.cpu.rip = (if Cc.eval cc (Flags.sub .q (u.cpu.regs.get left) (right.read u) u.cpu.flags)
        then offset l.actualEntry take else offset l.actualEntry (rows[k].1 + m)) ∧
      t.cpu.regs = u.cpu.regs ∧ t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let flags := Flags.sub .q (u.cpu.regs.get left) (right.read u) u.cpu.flags
  let a := withPC (withFlags u flags) (offset base rows[k].1)
  let t := withPC a
    (if Cc.eval cc flags then offset base take else offset base (rows[k].1 + m))
  have aStep : X86.step rows[j].2.2 u.cpu = a.cpu := by
    rw [compareRow]
    have advance : offset u.cpu.rip n = offset base rows[k].1 := by rw [pc, offsetAdd, branchPC]
    cases right with
    | reg r =>
      change X86.step ⟨.bin .cmp .q (.reg left) (.reg r), n⟩ u.cpu = _
      rw [stepCmpQ left r u n live, advance]
      rfl
    | imm v =>
      change X86.step ⟨.bin .cmp .q (.reg left) (.imm v), n⟩ u.cpu = _
      rw [stepCmpImmQ left v u n live, advance]
      rfl
  have tStep : X86.step rows[k].2.2 a.cpu = t.cpu := by
    rw [branchRow]
    have pcA : a.cpu.rip = offset base rows[k].1 := rfl
    have safe : canonical (offset a.cpu.rip m + delta) = true := by
      rw [pcA, target]
      exact entry.1.canonicalCode _ within
    rw [stepBranch cc delta a m live (fun _ => safe), pcA, target, offsetAdd]
    rfl
  have first := atStep (base := base) (stop := resume l) (s := u) (t := a) j image live pc
    (bodyAway entry j) (o := idle base rows[j].1 n)
    (by rw [compareRow]; simp [observe, idle, pc, base]) aStep rfl
  have second := atStep (base := base) (stop := resume l) (s := a) (t := t) k image live rfl
    (bodyAway entry k) (o := idle base rows[k].1 m)
    (by rw [branchRow]; rfl) tStep rfl
  refine ⟨t, chainAppend first second, rfl, rfl, rfl, live, ?_, ?_, rfl⟩
  · dsimp only [t, a, withPC, withFlags]
  · change flags.df = u.cpu.flags.df
    simp [flags, Flags.sub, Flags.fromResult]

end Quic.CrxCompact.X86_64

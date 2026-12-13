import Proofs.QuicCrxCompactX86Tail

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem branchTarget (base : Word) (i j : Nat) (d : Val) (k : Nat)
    (h : BitVec.ofNat 64 (i+j) + d = BitVec.ofNat 64 k) :
    offset (offset base i) j + d = offset base k := by
  rw [offsetAdd]
  simp only [offset, BitVec.add_assoc, h]

theorem frameImage {base : Word} {s t : State} (image : Image base s)
    (mem : t.cpu.mem = s.cpu.mem) (fr : frame s t) : Image base t := by
  intro j
  have exec := congrArg State.executable fr.2.2
  change t.executable = s.executable at exec
  rw [mem, exec]
  exact image j

def Scratch (r : GPR) : Prop :=
  r = .rax ∨ r = .rcx ∨ r = .rdx ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .r11

private theorem registerFrame {s : State} (r : GPR) (scratch : Scratch r)
    (v pc : Val) (flags : Flags) (df : flags.df = s.cpu.flags.df) :
    frame s (withPC (withFlags (withRegs s (s.cpu.regs.set r v)) flags) pc) := by
  rcases scratch with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only [withPC, withFlags, withRegs, Regs.set], df, rfl⟩

theorem movingQ {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (a b : GPR) (n : Nat) (scratch : Scratch a)
    (ins : rows[j].2.2 = ⟨.mov .q (.reg a) (.reg b), n⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1) :
    ∃ t, Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧
      t.cpu.regs = u.cpu.regs.set a (u.cpu.regs.get b) ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let t := withPC (withRegs u (u.cpu.regs.set a (u.cpu.regs.get b))) (offset u.cpu.rip n)
  refine ⟨t, ?_, ?_, rfl, rfl, live, registerFrame a scratch _ _ _ rfl⟩
  · exact atStep j image live pc (bodyAway entry _)
      (by rw [ins]; simp [observe, idle, pc]) (by rw [ins]; exact stepMovQ a b u n live) rfl
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]

theorem addingQ {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (a : GPR) (b : Source) (n : Nat) (scratch : Scratch a)
    (ins : rows[j].2.2 = ⟨.bin .add .q (.reg a) b.operand, n⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1) :
    ∃ t, Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧
      t.cpu.regs = u.cpu.regs.set a (u.cpu.regs.get a + b.read u) ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let t := added u a (b.read u) n
  refine ⟨t, ?_, ?_, rfl, rfl, live, registerFrame a scratch _ _ _ ?_⟩
  · exact atStep j image live pc (bodyAway entry _)
      (by rw [ins]; simp [observe, idle, pc]) (by rw [ins]; exact stepAddQ u a b n live) rfl
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]
  · simp [Flags.add, Flags.fromResult]

theorem loadingQ {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (a : GPR) (ea : Ea) (n : Nat) (scratch : Scratch a)
    (ins : rows[j].2.2 = ⟨.mov .q (.reg a) (.mem ea), n⟩) (unlocked : ea.lock = false)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (address : Word) (addressEq : ea.addr u.cpu (offset u.cpu.rip n) = address) :
    ∃ t, Chain ((machine os).step l) u [readAt l.actualEntry rows[j].1 n address 8] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧
      t.cpu.regs = u.cpu.regs.set a (word u.cpu.mem.read address) ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let t := withPC (withRegs u (u.cpu.regs.set a (word u.cpu.mem.read address))) (offset u.cpu.rip n)
  refine ⟨t, ?_, ?_, rfl, rfl, live, registerFrame a scratch _ _ _ rfl⟩
  · exact atStep j image live pc (bodyAway entry _)
      (by rw [ins]; simp only [observe, readAt, addressEq]; rw [pc])
      (by rw [ins, stepLoadQ a ea unlocked u n live, addressEq, ← readWordLayout]) rfl
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]

def decremented (s : State) (a : GPR) (n : Nat) : State :=
  let x := s.cpu.regs.get a
  withPC (withFlags (withRegs s (s.cpu.regs.set a (x-1))) (Flags.dec .q x s.cpu.flags))
    (offset s.cpu.rip n)

theorem stepDecQ (s : State) (a : GPR) (n : Nat) (live : s.cpu.ms = none) :
    X86.step ⟨.un .dec .q (.reg a), n⟩ s.cpu = (decremented s a n).cpu := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc,
    Size.mask, qMask, Flags.subResult, decremented, withPC, withRegs, withFlags, offset]

theorem decZero (s : State) (a : GPR) (n : Nat) :
    Cc.eval .e (decremented s a n).cpu.flags = decide ((s.cpu.regs.get a - 1) = 0#64) := by
  simp [decremented, withPC, withFlags, Cc.eval, Flags.dec, Flags.sub, Flags.subResult, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, qMask, BEq.beq]

theorem decBranch {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j k : Fin rows.length) (a : GPR) (n m : Nat) (scratch : Scratch a) (delta : Val)
    (decRow : rows[j].2.2 = ⟨.un .dec .q (.reg a), n⟩)
    (branchRow : rows[k].2.2 = ⟨.jcc .e delta, m⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1) (branchPC : rows[j].1 + n = rows[k].1)
    (take : Nat) (target : offset (offset l.actualEntry rows[k].1) m + delta = offset l.actualEntry take)
    (within : take ≤ x86Bytes.length) :
    ∃ t, Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n, idle l.actualEntry rows[k].1 m] t ∧
      t.cpu.rip = (if u.cpu.regs.get a - 1 = 0#64 then offset l.actualEntry take
        else offset l.actualEntry (rows[k].1+m)) ∧
      t.cpu.regs = u.cpu.regs.set a (u.cpu.regs.get a - 1) ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let d := decremented u a n
  let t := withPC d (if u.cpu.regs.get a - 1 = 0#64 then offset base take
    else offset base (rows[k].1+m))
  have dPC : d.cpu.rip = offset base rows[k].1 := by
    change offset u.cpu.rip n = _
    rw [pc, offsetAdd, branchPC]
  have bs : X86.step rows[k].2.2 d.cpu = t.cpu := by
    rw [branchRow]
    have safe : canonical (offset d.cpu.rip m + delta) = true := by
      rw [dPC, target]
      exact entry.1.canonicalCode _ within
    rw [stepBranch .e delta d m live (fun _ => safe), decZero, dPC, target, offsetAdd]
    simp [t, base]
  have e0 := atStep (base := base) (stop := resume l) (s := u) (t := d) j image live pc
    (bodyAway entry j) (o := idle base rows[j].1 n)
    (by rw [decRow]; simp [observe, idle, pc, base]) (by rw [decRow]; exact stepDecQ u a n live) rfl
  have e1 := atStep (base := base) (stop := resume l) (s := d) (t := t) k image live dPC
    (bodyAway entry k) (o := idle base rows[k].1 m)
    (by rw [branchRow]; simp [observe, idle, dPC]) bs rfl
  refine ⟨t, chainAppend e0 e1, rfl, rfl, rfl, live, registerFrame a scratch _ _ _ ?_⟩
  simp [withFlags, withRegs, Flags.dec, Flags.sub, Flags.fromResult]

theorem jumping {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (n : Nat) (d : Val) (dest : Nat)
    (ins : rows[j].2.2 = ⟨.jmp (.rel d), n⟩) (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (target : offset (offset l.actualEntry rows[j].1) n + d = offset l.actualEntry dest)
    (within : dest ≤ x86Bytes.length) :
    Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n] (withPC u (offset l.actualEntry dest)) := by
  apply atStep j image live pc (bodyAway entry _)
  · rw [ins]
    simp [observe, idle, pc]
  · rw [ins]
    have yes := entry.1.canonicalCode dest within
    have addr : offset l.actualEntry rows[j].1 + BitVec.ofNat 64 n + d = offset l.actualEntry dest := target
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip,
      pc, withPC]
    change (if canonical (offset l.actualEntry rows[j].1 + BitVec.ofNat 64 n + d)
      then {u.cpu with rip := offset l.actualEntry rows[j].1 + BitVec.ofNat 64 n + d, ms := none}
      else u.cpu.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")) = _
    rw [addr]
    simp [yes, live]
  · cases u
    rfl

end Quic.CrxCompact.X86_64

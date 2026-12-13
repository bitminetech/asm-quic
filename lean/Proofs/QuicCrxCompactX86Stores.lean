import Proofs.QuicCrxCompactX86ReadOnly

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def readWriteAt (base : Word) (off width : Nat) (a : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, offset base off, width⟩, [⟨.read, a, n⟩, ⟨.write, a, n⟩], []⟩

def withMem (s : State) (m : Mem) : State := {s with cpu := {s.cpu with mem := m}}

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem spaceWordImageApart {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (off : Nat) (fit : off+8 ≤ spaceSize) :
    ∀ i (j : Fin x86Bytes.length), i < 8 →
      offset (offset (key l s).space off) i ≠ offset l.actualEntry j := by
  let k := key l s
  let i := linkedImage os.profile
  have g : Geometry os.profile i k := entry.2.1
  have code := g.readValid (codeLoan i k) (by simp [reads])
  have size : (codeLoan i k).size = x86Bytes.length := by cases os <;> rfl
  intro n j hn same
  have hs := fitContains (offsetFits (spaceLoan k) g.spaceValid (off+n) 1
    (by change off+n+1 ≤ spaceSize; omega) (by decide) .write)
  have hc := fitContains (offsetFits (codeLoan i k) code j 1
    (by rw [size]; exact j.isLt) (by decide) .fetch)
  rw [offsetAdd] at same
  exact g.spaceReadSeparate _ (by simp [reads]) _ hs (same ▸ hc)

theorem storingQ {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (ea : Ea) (value : Source) (n : Nat)
    (ins : rows[j].2.2 = ⟨.mov .q (.mem ea) value.operand, n⟩) (unlocked : ea.lock = false)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (p : Word) (address : ea.addr u.cpu (offset u.cpu.rip n) = p)
    (apart : ∀ i (k : Fin x86Bytes.length), i < 8 → offset p i ≠ offset l.actualEntry k) :
    ∃ t, Chain ((machine os).step l) u [writeAt l.actualEntry rows[j].1 n p 8] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧ t.cpu.regs = u.cpu.regs ∧
      t.cpu.mem.read = encodeWord u.cpu.mem.read p (value.read u) ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  let mem := u.cpu.mem.writeSize .q p (value.read u)
  let t := withPC (withMem u mem) (offset u.cpu.rip n)
  have st : X86.step rows[j].2.2 u.cpu = t.cpu := by
    rw [ins]
    have eq : ea.addr u.cpu (u.cpu.rip + BitVec.ofNat 64 n) = p := address
    cases value <;>
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
        Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Size.mask,
        qMask, unlocked, Source.operand, Source.read, t, mem, withPC, withMem, offset, eq]
  have obs : observe rows[j].2.2 u.cpu = writeAt l.actualEntry rows[j].1 n p 8 := by
    rw [ins]
    cases value <;> (simp only [Source.operand, observe, writeAt, address]; rw [pc])
  refine ⟨t, atStep j image live pc (bodyAway entry _) obs st rfl, ?_, rfl,
    writeWordView _ _ _, live, preserveWordImage image apart _, ?_, rfl, rfl⟩
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]
  · dsimp only [t, withPC, withMem]

theorem subtractingMemQ {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (ea : Ea) (r : GPR) (n : Nat)
    (ins : rows[j].2.2 = ⟨.bin .sub .q (.mem ea) (.reg r), n⟩) (unlocked : ea.lock = false)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1)
    (p : Word) (address : ea.addr u.cpu (offset u.cpu.rip n) = p)
    (apart : ∀ i (k : Fin x86Bytes.length), i < 8 → offset p i ≠ offset l.actualEntry k) :
    ∃ t, Chain ((machine os).step l) u [readWriteAt l.actualEntry rows[j].1 n p 8] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧ t.cpu.regs = u.cpu.regs ∧
      t.cpu.mem.read = encodeWord u.cpu.mem.read p (word u.cpu.mem.read p - u.cpu.regs.get r) ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  let a := u.cpu.mem.readSize .q p
  let b := u.cpu.regs.get r
  let mem := u.cpu.mem.writeSize .q p (a-b)
  let t := withPC (withFlags (withMem u mem) (Flags.sub .q a b u.cpu.flags)) (offset u.cpu.rip n)
  have st : X86.step rows[j].2.2 u.cpu = t.cpu := by
    rw [ins]
    have eq : ea.addr u.cpu (u.cpu.rip + BitVec.ofNat 64 n) = p := address
    have eq' : ea.addr {u.cpu with flags := Flags.sub .q a b u.cpu.flags, ms := none}
        (u.cpu.rip + BitVec.ofNat 64 n) = p := by
      simpa only [Ea.addr, Ea.offset] using eq
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
      Value.trunc, Size.mask, qMask, unlocked, t, mem, a, b, withPC, withFlags, withMem, offset,
      Flags.subResult, eq, eq', a, b]
  have obs : observe rows[j].2.2 u.cpu = readWriteAt l.actualEntry rows[j].1 n p 8 := by
    rw [ins]
    simp only [observe, readWriteAt, address]
    rw [pc]
  refine ⟨t, atStep j image live pc (bodyAway entry _) obs st rfl, ?_, rfl, ?_,
    live, preserveWordImage image apart _, ?_, ?_, rfl⟩
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]
  · change mem.read = _
    rw [readWordLayout]
    exact writeWordView _ _ _
  · dsimp only [t, withPC, withFlags, withMem]
  · change (Flags.sub .q a b u.cpu.flags).df = u.cpu.flags.df
    simp [Flags.sub, Flags.fromResult]

end Quic.CrxCompact.X86_64

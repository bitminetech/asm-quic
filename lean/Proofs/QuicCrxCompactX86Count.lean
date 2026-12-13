import Proofs.QuicCrxCompactX86Fetch

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def idle (base : Word) (off width : Nat) : Observation :=
  ⟨⟨.fetch, offset base off, width⟩, [], []⟩

def readAt (base : Word) (off width : Nat) (a : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, offset base off, width⟩, [⟨.read, a, n⟩], []⟩

theorem atStep {base stop : Word} {s t : State} {o : Observation}
    (j : Fin rows.length) (image : Image base s) (live : s.cpu.ms = none)
    (pc : s.cpu.rip = offset base rows[j].1) (away : offset base rows[j].1 ≠ stop)
    (obs : observe rows[j].2.2 s.cpu = o)
    (next : X86.step rows[j].2.2 s.cpu = t.cpu)
    (outside : {t with cpu := s.cpu} = s) : Chain (step base stop) s [o] t := by
  have fetch := fetchImage image j pc
  have body : t = {s with cpu := X86.step rows[j].2.2 s.cpu} := by
    rw [next, ← outside]
  exact .next ⟨pc ▸ away, live, rows[j].2.2, fetch.1, fetch.2, obs.symm, body⟩ (.nil _)

private theorem rowWithin : ∀ j : Fin rows.length, rows[j].1 < 333 := by decide +kernel

theorem bodyAway {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (j : Fin rows.length) :
    offset l.actualEntry rows[j].1 ≠ resume l := by
  let k := key l s
  let image := linkedImage os.profile
  have geom : Geometry os.profile image k := entry.2.1
  have valid := geom.readValid (codeLoan image k) (by simp [reads])
  have size : (codeLoan image k).size = 333 := by cases os <;> rfl
  intro eq
  apply geom.resumeSeparate
  change (codeLoan image k).Contains (resume l)
  rw [← eq]
  have h := rowWithin j
  exact fitContains (offsetFits _ valid rows[j].1 1 (by omega) (by decide) .fetch)

def countTrace (k : Public) : List Observation :=
  [readAt k.entry 0 7 (offset k.space countOffset) 8, idle k.entry 7 4,
    idle k.entry 11 6, idle k.entry 324 5, readAt k.entry 329 1 k.stack 8]

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem aboveFour (x : Val) (f : Flags) (h : 4 < x.toNat) :
    Cc.eval .a (Flags.sub .q x 4#64 f) = true := by
  have cf : (Flags.sub .q x 4#64 f).cf = false := by
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]
    try omega
  have zf : (Flags.sub .q x 4#64 f).zf = false := by
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, qMask]
    intro same
    bv_omega
  simp [Cc.eval, cf, zf]

theorem countReject {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s)
    (over : 4 < (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat) :
    ∃ t, Chain ((machine os).step l) s (countTrace (key l s)) t ∧
      (machine os).complete l t ∧ (machine os).abi l s t ∧
      t.cpu.regs.rax = 2#64 ∧ t.cpu.mem = s.cpu.mem := by
  let k := key l s
  let count := s.cpu.mem.readSize .q (offset k.space countOffset)
  let a : State := {s with cpu := {s.cpu with regs := {s.cpu.regs with r8 := count}, rip := offset k.entry 7}}
  let b : State := {a with cpu := {a.cpu with flags := Flags.sub .q count 4#64 s.cpu.flags, rip := offset k.entry 11}}
  let c : State := {b with cpu := {b.cpu with rip := offset k.entry 324}}
  let d : State := {c with cpu := {c.cpu with regs := {c.cpu.regs with rax := 2}, rip := offset k.entry 329}}
  let t : State := {d with cpu := {d.cpu with regs := {d.cpu.regs with rsp := offset k.stack 8}, rip := k.resume}}
  have img : ∀ u : State, u.cpu.mem = s.cpu.mem → u.executable = s.executable → Image k.entry u := by
    intro u hm he j
    rw [hm, he]
    exact entry.1.image j
  have h0 : X86.step rows[0].2.2 s.cpu = a.cpu := by
    change X86.step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 416}), 7⟩ s.cpu = _
    simp [X86.step, Cpu.stopped, entry.1.live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Regs.set, Value.writeView, Value.trunc, Size.mask, a, count, k, offset, countOffset, entry.1.pc, key]
  have h1 : X86.step rows[1].2.2 a.cpu = b.cpu := by
    change X86.step ⟨.bin .cmp .q (.reg .r8) (.imm 4), 4⟩ a.cpu = _
    simp [X86.step, Cpu.stopped, entry.1.live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      a, b, offset, BitVec.add_assoc, qMask]
  have taken : Cc.eval .a (Flags.sub .q count 4#64 s.cpu.flags) = true := aboveFour _ _ over
  have safe : canonical (offset k.entry 324) = true := entry.1.canonicalCode 324 (by decide)
  have h2 : X86.step rows[2].2.2 b.cpu = c.cpu := by
    change X86.step ⟨.jcc .a 307, 6⟩ b.cpu = _
    have check : canonical (k.entry + 324#64) = true := safe
    simp [X86.step, Cpu.stopped, entry.1.live, Op.lockIllegal, b, a, c, taken, Cpu.setRipChecked,
      Cpu.setRip, offset, BitVec.add_assoc, check]
  have h3 : X86.step rows[79].2.2 c.cpu = d.cpu := by
    change X86.step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ c.cpu = _
    simp [X86.step, Cpu.stopped, entry.1.live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
      Size.mask, Regs.get, Regs.set, c, b, a, d, offset, BitVec.add_assoc]
  have h4 : X86.step rows[80].2.2 d.cpu = t.cpu := by
    change X86.step ⟨.ret, 1⟩ d.cpu = _
    simp [X86.step, Cpu.stopped, entry.1.live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
      Regs.get, Regs.set, Value.writeView, entry.1.link, entry.1.returnCanonical, t, d, c, b, a, k, key, offset]
  refine ⟨t, ?_, rfl, ⟨rfl, entry.1.live, rfl, ?_⟩, rfl, rfl⟩
  · have e0 := atStep (s := s) (t := a) ⟨0, by decide⟩ entry.1.image entry.1.live
      (by change s.cpu.rip = offset l.actualEntry 0; rw [offsetZero]; exact entry.1.pc) (bodyAway entry _)
      (o := readAt k.entry 0 7 (offset k.space countOffset) 8)
      (by change observe ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 416}), 7⟩ s.cpu = _;
          simp [observe, entry.1.pc, readAt, k, key, countOffset, offset, Ea.addr, Ea.offset, Regs.get]) h0 rfl
    have e1 := atStep (s := a) (t := b) ⟨1, by decide⟩ (img a rfl rfl) entry.1.live rfl
      (bodyAway entry _) (by rfl) h1 rfl
    have e2 := atStep (s := b) (t := c) ⟨2, by decide⟩ (img b rfl rfl) entry.1.live rfl
      (bodyAway entry _) (by rfl) h2 rfl
    have e3 := atStep (s := c) (t := d) ⟨79, by decide⟩ (img c rfl rfl) entry.1.live rfl
      (bodyAway entry _) (by rfl) h3 rfl
    have e4 := atStep (s := d) (t := t) ⟨80, by decide⟩ (img d rfl rfl) entry.1.live rfl
      (bodyAway entry _) (by rfl) h4 rfl
    exact chainAppend e0 (chainAppend e1 (chainAppend e2 (chainAppend e3 e4)))
  · unfold frame
    refine ⟨?_, ?_, rfl⟩
    · cases s; rfl
    · simp [t, d, c, b, a, Flags.sub, Flags.fromResult]

end Quic.CrxCompact.X86_64

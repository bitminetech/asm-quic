import Expected.QuicSetLossTimerX86_64LossGate

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

set_option maxRecDepth 4096

private theorem jumpTaken (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc cc disp, 6⟩ s = {s with rip := s.rip + 6#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem jumpSkipped (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 6⟩ s = {s with rip := s.rip + 6#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

private theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  have zero : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using zero

theorem loss_gate_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 78 → memoryImage base s.mem = image →
    canonical (base + 337) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if s.regs.r12 ≠ unset then 2 else if earlyCommit s then 4 else 5) ∧
      t.rip = base + (if earlyCommit s then 337 else 101) ∧ t.ms = none ∧
      t.regs = (if earlyCommit s then s.regs else {s.regs with rbp := 0}) ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc imageS target
  let state := s.mem.readSize .q (s.regs.rbx + 8)
  let a : Cpu := {s with rip := base + 82, flags := Flags.sub .q s.regs.r12 unset s.flags}
  let b : Cpu := {a with rip := base + 88}
  let c : Cpu := {b with rip := base + 93, flags := Flags.sub .q state 3 b.flags}
  let d : Cpu := {c with rip := base + 99}
  let t0 : Cpu := {a with rip := base + 337}
  let t1 : Cpu := {c with rip := base + 337}
  let t2 : Cpu := {d with
    rip := base + 101
    regs := {s.regs with rbp := 0}
    flags := Flags.logic .d 0 d.undefBit.1 d.flags
    oracle := d.undefBit.2.oracle}
  let i0 : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  let i1 : Instr := ⟨.jcc .ne 249, 6⟩
  let i2 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
  let i3 : Instr := ⟨.jcc .ae 238, 6⟩
  let i4 : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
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
  have ht2 : step i4 d = t2 := by
    simp [i4, a, b, c, d, t2, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Cpu.undefBit, BitVec.add_assoc]
  have eqFlag : a.flags.zf = (s.regs.r12 == unset) := zeroFlag _ _ _
  have carryFlag : c.flags.cf = decide (state.toNat < 3) := by
    simp [c, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, ones]
  have pc0 : a.rip + 6#64 + 249 = base + 337 := by
    simp only [a, BitVec.add_assoc]
    rfl
  have pc1 : c.rip + 6#64 + 238 = base + 337 := by
    simp only [c, BitVec.add_assoc]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : k < 2^64) (loc : u.rip = base + BitVec.ofNat 64 k)
      (i : Instr) (same : u.mem = s.mem) (decoded : decode (image.drop k) = some i) :
      fetch base u = some i := by
    unfold fetch
    rw [same, imageS, loc]
    have cancels : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by bv_omega
    rwa [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have f0 := fetchAt s 78 (by decide) pc i0 rfl (by decide)
  have f1 := fetchAt a 82 (by decide) rfl i1 rfl (by decide)
  have f2 := fetchAt b 88 (by decide) rfl i2 rfl (by decide)
  have f3 := fetchAt c 93 (by decide) rfl i3 rfl (by decide)
  have f4 := fetchAt d 99 (by decide) rfl i4 rfl (by decide)
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  by_cases hasLoss : s.regs.r12 ≠ unset
  · have cond : Cc.eval .ne a.flags = true := by simp [Cc.eval, eqFlag, hasLoss]
    have hit : step i1 a = t0 := by
      refine (jumpTaken a .ne 249 live cond (by rw [pc0]; exact target)).trans ?_
      rw [pc0]
    have run := one s a t0 i0 live f0 ha <| one a t0 t0 i1 live f1 hit (.done t0)
    have early : earlyCommit s := Or.inl hasLoss
    refine ⟨_, t0, run, ?_, ?_, live, ?_, rfl, rfl⟩ <;> simp [hasLoss, early, t0, a]
  · have cond : Cc.eval .ne a.flags = false := by simp [Cc.eval, eqFlag, Classical.not_not.mp hasLoss]
    have skip : step i1 a = b := by
      refine (jumpSkipped a .ne 249 live cond).trans ?_
      simp only [a, b, BitVec.add_assoc]
      rfl
    by_cases closing : 3 ≤ state.toNat
    · have cond' : Cc.eval .ae c.flags = true := by simp [Cc.eval, carryFlag, Nat.not_lt.mpr closing]
      have hit : step i3 c = t1 := by
        refine (jumpTaken c .ae 238 live cond' (by rw [pc1]; exact target)).trans ?_
        rw [pc1]
      have run := one s a t1 i0 live f0 ha <| one a b t1 i1 live f1 skip <|
        one b c t1 i2 live f2 hc <| one c t1 t1 i3 live f3 hit (.done t1)
      have early : earlyCommit s := Or.inr closing
      refine ⟨_, t1, run, ?_, ?_, live, ?_, rfl, rfl⟩ <;> simp [hasLoss, early, t1, a, b, c]
    · have cond' : Cc.eval .ae c.flags = false := by simp [Cc.eval, carryFlag, Nat.lt_of_not_ge closing]
      have skip' : step i3 c = d := by
        refine (jumpSkipped c .ae 238 live cond').trans ?_
        simp only [c, d, BitVec.add_assoc]
        rfl
      have run := one s a t2 i0 live f0 ha <| one a b t2 i1 live f1 skip <|
        one b c t2 i2 live f2 hc <| one c d t2 i3 live f3 skip' <|
        one d t2 t2 i4 live f4 ht2 (.done t2)
      have late : ¬earlyCommit s := fun h => h.elim hasLoss closing
      refine ⟨_, t2, run, ?_, ?_, live, ?_, rfl, rfl⟩ <;> simp [hasLoss, late, t2]

theorem loss_gate_equal : LossGateExpected := by
  intro base s live pc img commit
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, _⟩ := loss_gate_with_ambient base s live pc img commit
  exact ⟨trace, t, run, obs, loc, alive, regs, mem⟩

end Quic.SetLossTimer.X86_64

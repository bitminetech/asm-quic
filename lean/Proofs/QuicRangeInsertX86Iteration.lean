import Expected.QuicRangeInsertX86Iteration

namespace Quic.RangeInsert.X86_64
open X86

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      bv_omega
    rw [equality]
    exact apart (i+1) (by omega)

theorem keepImage (base p value : Val) (m : Mem)
    (h : HasImage base m) (apart : Apart base p) : HasImage base (m.writeSize .q p value) := by
  intro i hi
  unfold Mem.writeSize
  rw [writeN_other, h i hi]
  intro j hj
  exact (apart j hj i hi).symm

private theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (img : HasImage base s.mem) (pc : s.rip = addr base off) (bound : off < 2^64)
    (decoded : decode (image.drop off) = some i) : fetch base s = some i := by
  have mapped : (List.range image.length).map (fun j => UInt8.ofBitVec (s.mem.read (addr base j))) = image := by
    apply List.ext_getElem
    · simp
    · intro j h hj
      simp [List.getElem_map, List.getElem_range, img j hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold fetch
  rw [mapped, pc]
  have sub : addr base off - base = BitVec.ofNat 64 off := by unfold addr; bv_omega
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact decoded

theorem nextTraceAt {base : Val} {s t u : Cpu} {es : List Event} {e : Event} (off : Nat) (i : Instr)
    (img : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = addr base off) (bound : off < 2^64)
    (decoded : decode (image.drop off) = some i) (seen : observe base s off = e)
    (exec : step i s = t) (tail : Traced base es t u) : Traced base (e::es) s u :=
  .next pc seen live (fetchAt base s off i img pc bound decoded) (exec.symm ▸ tail)

theorem traced_steps {base : Val} {es : List Event} {s t : Cpu}
    (trace : Traced base es s t) : CountedSteps base es.length s t := by
  induction trace with
  | nil => exact .zero _
  | next _ _ live loaded _ ih => exact .next live loaded ih

theorem appendTrace {base : Val} {es fs : List Event} {s t u : Cpu}
    (first : Traced base es s t) (rest : Traced base fs t u) : Traced base (es++fs) s u := by
  induction first with
  | nil => exact rest
  | next pc seen live loaded _ ih => exact .next pc seen live loaded (ih rest)

def move (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

def flagsAt (s : Cpu) (f : Flags) (pc : Val) : Cpu :=
  {s with flags := f, rip := pc}

def memAt (s : Cpu) (m : Mem) (pc : Val) : Cpu :=
  {s with mem := m, rip := pc}

theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem load (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Val))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView]
  try (cases d <;> rfl)

theorem store (s : Cpu) (src b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some b, disp := disp}) (.reg src), n⟩ s =
      memAt s (s.mem.writeSize .q (s.regs.get b + (↑disp : Val)) (s.regs.get src))
        (s.rip + BitVec.ofNat 64 n) := by
  simp [memAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeMem, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

theorem addr_add (b : Val) (m n : Nat) :
    addr b m + BitVec.ofNat 64 n = addr b (m+n) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem lea (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.lea .q d {base := some b, disp := disp}, n⟩ s =
      move s d (s.regs.get b + (↑disp : Val)) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.offset, Value.writeView]
  try (cases d <;> rfl)

theorem mov (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg b), n⟩ s =
      move s d (s.regs.get b) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, allOnes]
  try (cases d <;> rfl)

theorem cmp (s : Cpu) (a b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), n⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags)
        (s.rip + BitVec.ofNat 64 n) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes]

private theorem aluAdd (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ s =
      move (flagsAt s (Flags.add .q s.regs.rax s.regs.rdi s.flags) (s.rip + 3)) .rax
        (s.regs.rax + s.regs.rdi) (s.rip + 3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.addResult]

private def shifted (s : Cpu) : Cpu :=
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  let v := s.regs.rax <<< (4 : Nat)
  move (flagsAt s (Flags.shiftFlags .shl .q s.regs.rax v 4 cf ofl af s.flags) (s.rip + 4)) .rax v (s.rip + 4)

private theorem aluShl (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩ s = shifted s := by
  simp [shifted, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.shiftCount]

private def decrement (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.dec .q s.regs.r9 s.flags) (s.rip + 3))
    .r9 (s.regs.r9 - 1) (s.rip + 3)

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_traced : IterationExpected := by
  intro base s image live pc canon more apartLo apartHi
  let a := pairBase s
  let lo := s.mem.readSize .q (a + 64)
  let hi := s.mem.readSize .q (a + 72)
  let m₁ := s.mem.writeSize .q (a + 80) lo
  let m₂ := m₁.writeSize .q (a + 88) hi
  let p₁ := flagsAt s (Flags.sub .q s.regs.r9 s.regs.rsi s.flags) (addr base 42)
  let p₂ := {p₁ with rip := addr base 44}
  let p₃ := move p₂ .rax s.regs.r9 (addr base 47)
  let p₄ := shifted p₃
  let p₅ := move (flagsAt p₄ (Flags.add .q p₄.regs.rax p₄.regs.rdi p₄.flags) (addr base 54)) .rax a (addr base 54)
  let p₆ := move p₅ .r10 lo (addr base 58)
  let p₇ := move p₆ .r11 hi (addr base 62)
  let p₈ := memAt p₇ m₁ (addr base 66)
  let p₉ := memAt p₈ m₂ (addr base 70)
  let p₁₀ := {decrement p₉ with rip := addr base 73}
  let t := {p₁₀ with rip := addr base 39}
  have image₁ := keepImage base (a + 80) lo s.mem image apartLo
  have image₂ := keepImage base (a + 88) hi m₁ image₁ apartHi
  have p₄live : p₄.ms = none := by
    simpa [p₄, p₃, shifted, Cpu.undefBit, move, flagsAt, p₂, p₁] using live
  have p₄pc : p₄.rip = addr base 51 := addr_add base 47 4
  refine ⟨t, ?_, rfl, p₄live, rfl, rfl, ?_⟩
  · refine nextTraceAt 39 ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩ image live pc (by decide)
      (by decide +kernel) (t := p₁) rfl ?_ ?_
    · rw [cmp s .r9 .rsi 3 live, pc]
      exact congrArg (flagsAt s (Flags.sub .q s.regs.r9 s.regs.rsi s.flags)) (addr_add base 39 3)
    refine nextTraceAt 42 ⟨.jcc .be 31, 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p₂) rfl ?_ ?_
    · have cf : p₁.flags.cf = false := by
        change (Flags.sub .q s.regs.r9 s.regs.rsi s.flags).cf = false
        rw [carry]
        exact decide_eq_false (by omega)
      have zf : p₁.flags.zf = false := by
        change (Flags.sub .q s.regs.r9 s.regs.rsi s.flags).zf = false
        simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
        bv_omega
      simp [step, Cpu.stopped, show p₁.ms = none from live, Op.lockIllegal, Cc.eval, cf, zf, Cpu.setRip, p₂]
      exact addr_add base 42 2
    refine nextTraceAt 44 ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p₃) rfl ?_ ?_
    · rw [mov p₂ .rax .r9 3 live]
      exact congrArg (move p₂ .rax s.regs.r9) (addr_add base 44 3)
    refine nextTraceAt 47 ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩ image live rfl (by decide)
      (by decide +kernel) (t := p₄) rfl (aluShl p₃ live) ?_
    refine nextTraceAt 51 ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ image p₄live p₄pc (by decide)
      (by decide +kernel) (t := p₅) rfl ?_ ?_
    · erw [aluAdd p₄ p₄live, p₄pc, show addr base 51 + 3 = addr base 54 from addr_add base 51 3]
      rfl
    refine nextTraceAt 54 ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 64}), 4⟩ image p₄live rfl (by decide)
      (by decide +kernel) (t := p₆) rfl ?_ ?_
    · erw [load p₅ .r10 .rax 64 4 p₄live]
      exact congrArg (move p₅ .r10 lo) (addr_add base 54 4)
    refine nextTraceAt 58 ⟨.mov .q (.reg .r11) (.mem {base := some .rax, disp := 72}), 4⟩ image p₄live rfl (by decide)
      (by decide +kernel) (t := p₇) rfl ?_ ?_
    · erw [load p₆ .r11 .rax 72 4 p₄live]
      exact congrArg (move p₆ .r11 hi) (addr_add base 58 4)
    refine nextTraceAt 62 ⟨.mov .q (.mem {base := some .rax, disp := 80}) (.reg .r10), 4⟩ image p₄live rfl (by decide)
      (by decide +kernel) (t := p₈) rfl ?_ ?_
    · erw [store p₇ .r10 .rax 80 4 p₄live]
      exact congrArg (memAt p₇ m₁) (addr_add base 62 4)
    refine nextTraceAt 66 ⟨.mov .q (.mem {base := some .rax, disp := 88}) (.reg .r11), 4⟩ image₁ p₄live rfl (by decide)
      (by decide +kernel) (t := p₉) rfl ?_ ?_
    · erw [store p₈ .r11 .rax 88 4 p₄live]
      exact congrArg (memAt p₈ m₂) (addr_add base 66 4)
    refine nextTraceAt 70 ⟨.un .dec .q (.reg .r9), 3⟩ image₂ p₄live rfl (by decide)
      (by decide +kernel) (t := p₁₀) rfl ?_ ?_
    · simp [decrement, p₁₀, step, Cpu.stopped, show p₉.ms = none from p₄live,
        Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
        Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get, Regs.set, Value.trunc,
        Size.mask, allOnes, move, flagsAt, Flags.subResult]
      exact addr_add base 70 3
    refine nextTraceAt 73 ⟨.jmp (.rel (-36)), 2⟩ image₂ p₄live rfl (by decide)
      (by decide +kernel) (t := t) rfl ?_ (.nil _)
    have target : p₁₀.rip + 2#64 + 18446744073709551580#64 = addr base 39 := by
      change addr base 73 + 2#64 + 18446744073709551580#64 = _
      unfold addr
      bv_omega
    simp [step, Cpu.stopped, show p₁₀.ms = none from p₄live, Op.lockIllegal, Cpu.setRipChecked, target, t, canon]
  · intro r h₀ h₁ h₂ h₃
    cases r <;> first | contradiction | rfl

end Quic.RangeInsert.X86_64

import Expected.QuicRangeRemoveX86Trace
import Expected.QuicRangeRemoveX86Iteration

namespace Quic.RangeRemove.X86_64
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

private theorem mov (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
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
    step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s =
      move (flagsAt s (Flags.add .q s.regs.r9 s.regs.rcx s.flags) (s.rip + 3)) .r9
        (s.regs.r9 + s.regs.rcx) (s.rip + 3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.addResult]

private def shifted (s : Cpu) : Cpu :=
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  let v := s.regs.r9 <<< (4 : Nat)
  move (flagsAt s (Flags.shiftFlags .shl .q s.regs.r9 v 4 cf ofl af s.flags) (s.rip + 4)) .r9 v (s.rip + 4)

private theorem aluShl (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩ s = shifted s := by
  simp [shifted, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.shiftCount]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_traced : IterationTraceExpected := by
  intro base s image live pc canon more apartLo apartHi
  let i := s.regs.rsi + 1
  let a := rangeSource s
  let first := s.mem.readSize .q a
  let m1 := s.mem.writeSize .q (a-16) first
  let second := m1.readSize .q (a+8)
  let m2 := m1.writeSize .q (a-8) second
  let p1 := move s .r8 i (addr base 26)
  let p2 := flagsAt p1 (Flags.sub .q i s.regs.rdx s.flags) (addr base 29)
  let p3 := {p2 with rip := addr base 31}
  let p4 := move p3 .r9 i (addr base 34)
  let p5 := shifted p4
  let p6 := move (flagsAt p5 (Flags.add .q p5.regs.r9 p5.regs.rcx p5.flags) (addr base 41)) .r9 a (addr base 41)
  let p7 := move p6 .rax first (addr base 44)
  let p8 := memAt p7 m1 (addr base 48)
  let p9 := move p8 .rax second (addr base 52)
  let p10 := memAt p9 m2 (addr base 56)
  let p11 := move p10 .rsi i (addr base 59)
  let t := {p11 with rip := addr base 22}
  have image1 := keepImage base (a-16) first s.mem image apartLo
  have image2 := keepImage base (a-8) second m1 image1 apartHi
  have p5live : p5.ms = none := by
    simpa [p5, p4, shifted, Cpu.undefBit, move, flagsAt, p3, p2, p1] using live
  have p5pc : p5.rip = addr base 38 := addr_add base 34 4
  refine ⟨t, ?_, rfl, p5live, rfl, rfl, ?_⟩
  · refine nextTraceAt 22 ⟨.lea .q .r8 {base := some .rsi, disp := 1}, 4⟩ image live pc (by decide)
      (by decide +kernel) (t := p1) rfl ?_ ?_
    · erw [lea s .r8 .rsi 1 4 live, pc]
      exact congrArg (move s .r8 i) (addr_add base 22 4)
    refine nextTraceAt 26 ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p2) rfl ?_ ?_
    · rw [cmp p1 .r8 .rdx 3 live]
      exact congrArg (flagsAt p1 (Flags.sub .q i s.regs.rdx s.flags)) (addr_add base 26 3)
    refine nextTraceAt 29 ⟨.jcc .ae 30, 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p3) rfl ?_ ?_
    · have cf : p2.flags.cf = true := by
        change (Flags.sub .q i s.regs.rdx s.flags).cf = true
        rw [carry]
        exact decide_eq_true more
      simp [step, Cpu.stopped, show p2.ms = none from live, Op.lockIllegal, Cc.eval, cf, Cpu.setRip, p3]
      exact addr_add base 29 2
    refine nextTraceAt 31 ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p4) rfl ?_ ?_
    · rw [mov p3 .r9 .r8 3 live]
      exact congrArg (move p3 .r9 i) (addr_add base 31 3)
    refine nextTraceAt 34 ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩ image live rfl (by decide)
      (by decide +kernel) (t := p5) rfl (aluShl p4 live) ?_
    refine nextTraceAt 38 ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ image p5live p5pc (by decide)
      (by decide +kernel) (t := p6) rfl ?_ ?_
    · erw [aluAdd p5 p5live, p5pc, show addr base 38 + 3 = addr base 41 from addr_add base 38 3]
      change move (flagsAt p5 (Flags.add .q p5.regs.r9 p5.regs.rcx p5.flags) (addr base 41)) .r9
        ((i <<< (4 : Nat)) + s.regs.rcx) (addr base 41) = _
      rw [BitVec.add_comm]
      rfl
    refine nextTraceAt 41 ⟨.mov .q (.reg .rax) (.mem {base := some .r9}), 3⟩ image p5live rfl (by decide)
      (by decide +kernel) (t := p7) rfl ?_ ?_
    · erw [load p6 .rax .r9 0 3 p5live]
      change move p6 .rax (s.mem.readSize .q (a + 0#64)) (addr base 41 + 3#64) = _
      rw [BitVec.add_zero, show addr base 41 + 3#64 = addr base 44 from addr_add base 41 3]
    refine nextTraceAt 44 ⟨.mov .q (.mem {base := some .r9, disp := -16}) (.reg .rax), 4⟩ image p5live rfl
      (by decide) (by decide +kernel) (t := p8) rfl ?_ ?_
    · erw [store p7 .rax .r9 (-16) 4 p5live]
      change memAt p7 (s.mem.writeSize .q (a + -16) first) (addr base 44 + 4#64) = _
      rw [← BitVec.sub_eq_add_neg, show addr base 44 + 4#64 = addr base 48 from addr_add base 44 4]
    refine nextTraceAt 48 ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 8}), 4⟩ image1 p5live rfl
      (by decide) (by decide +kernel) (t := p9) rfl ?_ ?_
    · erw [load p8 .rax .r9 8 4 p5live]
      exact congrArg (move p8 .rax second) (addr_add base 48 4)
    refine nextTraceAt 52 ⟨.mov .q (.mem {base := some .r9, disp := -8}) (.reg .rax), 4⟩ image1 p5live rfl
      (by decide) (by decide +kernel) (t := p10) rfl ?_ ?_
    · erw [store p9 .rax .r9 (-8) 4 p5live]
      change memAt p9 (m1.writeSize .q (a + -8) second) (addr base 52 + 4#64) = _
      rw [← BitVec.sub_eq_add_neg, show addr base 52 + 4#64 = addr base 56 from addr_add base 52 4]
    refine nextTraceAt 56 ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩ image2 p5live rfl (by decide)
      (by decide +kernel) (t := p11) rfl ?_ ?_
    · rw [mov p10 .rsi .r8 3 p5live]
      exact congrArg (move p10 .rsi i) (addr_add base 56 3)
    refine nextTraceAt 59 ⟨.jmp (.rel (-39)), 2⟩ image2 p5live rfl (by decide)
      (by decide +kernel) (t := t) rfl ?_ (.nil _)
    have target : p11.rip + 2#64 + -39#64 = addr base 22 := by
      change addr base 59 + 2#64 + -39#64 = _
      unfold addr
      bv_omega
    change p11.rip + 2#64 + 18446744073709551577#64 = addr base 22 at target
    simp [step, Cpu.stopped, show p11.ms = none from p5live, Op.lockIllegal, Cpu.setRipChecked, target, t, canon]
  · intro r h0 h1 h2 h3
    cases r <;> first | contradiction | rfl

theorem iteration : IterationExpected := by
  intro base s image live pc canon more apartLo apartHi
  obtain ⟨t, trace, rest⟩ := iteration_traced base s image live pc canon more apartLo apartHi
  exact ⟨t, traced_steps trace, rest⟩

end Quic.RangeRemove.X86_64

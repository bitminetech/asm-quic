import Expected.QuicPTOPeriodUncappedX86_64Invalid

namespace Quic.PTOPeriodUncapped.X86_64
open X86

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

theorem zero (a b : BitVec 64) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private def move (s : Cpu) (r : GPR) (v pc : Word) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem loadWord (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Word))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView]
  try (cases d <;> rfl)

private def compare (s : Cpu) (lhs rhs pc : Word) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

private theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

private theorem fetchedStep (base : Word) (s u : Cpu) (off : Nat) (i : Instr)
    (image : memoryImage base s.mem = byteImage) (live : s.ms = none)
    (pc : s.rip = address base off) (decoded : decodeInstruction (byteImage.drop off) = some i)
    (ev : observe i s = event) (exec : step i s = u) (rest : Fetched base u trace t) :
    Fetched base s (event :: trace) t := by
  have bound : off < 2^64 := by
    by_cases h : off < byteImage.length
    · change off < 108 at h
      omega
    · have empty : byteImage.drop off = [] := List.drop_eq_nil_of_le (by omega)
      rw [empty] at decoded
      cases decoded
  have fetched : fetch base s = some i := by
    unfold fetch
    rw [image, pc]
    have cancel : address base off - base = BitVec.ofNat 64 off := by
      unfold address
      bv_omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact decoded
  rw [← ev]
  rw [← exec] at rest
  exact .next live fetched rest

private theorem cmpSpace (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ s =
      compare s s.regs.rsi 2 (s.rip + 4#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

private theorem moveStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s =
      move s .rax 2 (s.rip + 5#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]

private theorem nextPC (base : Word) (m n : Nat) :
    address base m + BitVec.ofNat 64 n = address base (m+n) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem invalid_space_equal : ExpectedInvalidSpace := by
  intro base s readable writable executable e bad
  let space := (inputs s).space
  let q3 := move s .rsi space (address base 3)
  let q7 := compare q3 space 2 (address base 7)
  let q109 := {q7 with rip := address base 102}
  let q114 := move q109 .rax 2 (address base 107)
  let t := {q114 with
    regs := {q114.regs with rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp}
  have outcome : result (inputs s) = (2, none) := by
    simp [result, period, show ¬ (inputs s).space.toNat ≤ 2 by omega]
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold invalidTrace
    apply fetchedStep base s q3 0 ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩ e.image e.live
    · simpa [address] using e.ip
    · decide +kernel
    · simp [observe, Ea.addr, Ea.offset, Regs.get, e.ip, address]
    · have exec := loadWord s .rsi .rsi 0 3 e.live
      change step ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩ s = _ at exec
      rw [exec, e.ip]
      change move s .rsi (s.mem.readSize .q (s.regs.rsi + 0#64)) (base + 3#64) = q3
      rw [BitVec.add_zero]
      rfl
    apply fetchedStep base q3 q7 3 ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · rw [cmpSpace q3 e.live]
      change compare q3 space 2 (address base 3 + 4#64) = _
      rw [nextPC base 3 4]
    apply fetchedStep base q7 q109 7 ⟨.jcc .a 93, 2⟩ e.image e.live rfl (by decide +kernel) rfl
    · have cf : q7.flags.cf = false := by
        change (Flags.sub .q space 2 s.flags).cf = false
        rw [carry]
        exact decide_eq_false (p := space.toNat < (2#64).toNat) (by change ¬ (inputs s).space.toNat < 2; omega)
      have zf : q7.flags.zf = false := by
        change (Flags.sub .q space 2 s.flags).zf = false
        rw [zero]
        apply beq_eq_false_iff_ne.mpr
        intro eq
        have h := congrArg BitVec.toNat eq
        change (inputs s).space.toNat = 2 at h
        omega
      have ip : q7.rip + 2#64 + 93#64 = address base 102 := by
        change address base 7 + 2#64 + 93#64 = _
        rw [nextPC base 7 2, nextPC base 9 93]
      have target : canonical (address base 102) = true := e.canonicalCode 102 (by decide)
      simp [step, Cpu.stopped, show q7.ms = none from e.live, Op.lockIllegal, Cc.eval, cf, zf,
        Cpu.setRipChecked, ip, q109, target]
    apply fetchedStep base q109 q114 102 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · rw [moveStatus q109 e.live]
      change move q109 .rax 2 (address base 102 + 5#64) = _
      rw [nextPC base 102 5]
    apply fetchedStep base q114 t 107 ⟨.ret, 1⟩ e.image e.live rfl (by decide +kernel) rfl
    · exact ret q114 e.live e.canonicalReturn
    exact .done t
  · simp only [referenceMemory, outcome]
    rfl
  · refine ⟨?_, rfl, rfl, e.live, rfl, rfl⟩
    rw [outcome]
    rfl

#print axioms invalid_space_equal

end Quic.PTOPeriodUncapped.X86_64

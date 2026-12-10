import Expected.QuicPTOPeriodX86_64Variance
import Proofs.QuicPTOPeriodReference

namespace Quic.PTOPeriod.X86_64
open X86

set_option maxRecDepth 4096

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem zero (a b : BitVec 64) (f : Flags) :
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
    (pc : s.rip = address base off) (decoded : decodeFull (byteImage.drop off) = some i)
    (ev : observe i s = event) (exec : step i s = u) (rest : FetchedFull base u trace t) :
    FetchedFull base s (event :: trace) t := by
  have bound : off < 2^64 := by
    by_cases h : off < byteImage.length
    · change off < 115 at h
      omega
    · have empty : byteImage.drop off = [] := List.drop_eq_nil_of_le (by omega)
      rw [empty] at decoded
      cases decoded
  have fetched : fetchFull base s = some i := by
    unfold fetchFull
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

private def varianceShift : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 62), 4⟩

private theorem shiftVariance (s : Cpu) (live : s.ms = none) :
    step varianceShift s =
      let v := s.regs.r8 >>> (62 : Nat)
      let (cfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      let (afU, s) := s.undefBit
      move (s.setFlags (Flags.shiftFlags .shr .q s.regs.r8 v 62 cfU ofU afU s.flags))
        .r8 v (s.rip + 4#64) := by
  simp [varianceShift, move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Regs.get, Size.mask, Flags.shiftCount, allOnes]

private theorem shiftZF (a : Word) (f : Flags) (cu ou au : Bool) :
    (Flags.shiftFlags .shr .q a (a >>> (62 : Nat)) 62 cu ou au f).zf =
      ((a >>> (62 : Nat)) == 0) := by
  unfold Flags.shiftFlags
  simp [Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allOnes]

theorem variance_overflow_equal : ExpectedVariance := by
  intro base s readable writable executable e _ _ valid bad
  let space := (inputs s).space
  let variance := (inputs s).variance
  let q3 := move s .rsi space (address base 3)
  let q7 := compare q3 space 2 (address base 7)
  let q9 := {q7 with rip := address base 9}
  let q16 := move q9 .rax variance (address base 16)
  let q19 := move q16 .r8 variance (address base 19)
  let cfU := q19.undefBit.1
  let d1 := q19.undefBit.2
  let ofU := d1.undefBit.1
  let d2 := d1.undefBit.2
  let afU := d2.undefBit.1
  let d3 := d2.undefBit.2
  let shifted := variance >>> (62 : Nat)
  let q23 := move (d3.setFlags (Flags.shiftFlags .shr .q variance shifted 62 cfU ofU afU d3.flags))
    .r8 shifted (address base 23)
  let q109 := {q23 with rip := address base 109}
  let q114 := move q109 .rax 2 (address base 114)
  let t := {q114 with
    regs := {q114.regs with rsp := s.regs.rsp + 8},
    rip := s.mem.readSize .q s.regs.rsp}
  have outcome : result (inputs s) = (2, none) := by
    rw [← checkedPeriod_eq]
    change (if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then _ else _) = _
    rw [if_pos (Or.inr bad)]
  refine ⟨t, ?_, ?_, ?_, rfl⟩
  · unfold varianceTrace
    apply fetchedStep base s q3 0 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ e.image e.live
    · simpa [address] using e.ip
    · decide +kernel
    · simp [observe, Ea.addr, Ea.offset, Regs.get, e.ip, address]
    · have exec := loadWord s .rsi .rsi 0 3 e.live
      change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = _ at exec
      rw [exec, e.ip]
      change move s .rsi (s.mem.readSize .q (s.regs.rsi + 0#64)) (base + 3#64) = q3
      rw [BitVec.add_zero]
      rfl
    apply fetchedStep base q3 q7 3 ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · rw [cmpSpace q3 e.live]
      change compare q3 space 2 (address base 3 + 4#64) = _
      rw [nextPC base 3 4]
    apply fetchedStep base q7 q9 7 ⟨.jcc .a 100, 2⟩ e.image e.live rfl (by decide +kernel) rfl
    · have branch : Cc.eval .a q7.flags = false := by
        change (! (Flags.sub .q space 2 s.flags).cf && ! (Flags.sub .q space 2 s.flags).zf) = false
        rw [carry, zero]
        by_cases equal : space = 2
        · simp [equal]
        · have lt : space.toNat < (2#64).toNat := by
            have hn : space.toNat ≠ (2#64).toNat := fun c => equal (BitVec.eq_of_toNat_eq c)
            change space.toNat ≤ 2 at valid
            change space.toNat ≠ 2 at hn
            change space.toNat < 2
            omega
          change space.toNat < (OfNat.ofNat 2 : Word).toNat at lt
          rw [decide_eq_true lt]
          rfl
      simp [step, Cpu.stopped, show q7.ms = none from e.live, Op.lockIllegal, branch, Cpu.setRip,
        show q7.rip + 2#64 = address base 9 from nextPC base 7 2, q9]
    apply fetchedStep base q9 q16 9 ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩
      e.image e.live rfl (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, varianceOffset, q9, q7, q3, move, compare, Regs.set]
    · have exec := loadWord q9 .rax .rdi 2280 7 e.live
      change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩ q9 = _ at exec
      rw [exec]
      change move q9 .rax variance (address base 9 + 7#64) = _
      rw [nextPC base 9 7]
    apply fetchedStep base q16 q19 16 ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · have live : q16.ms = none := e.live
      simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, allOnes, Value.writeView,
        move, show q16.regs.get .rax = variance from rfl,
        show q16.rip + 3#64 = address base 19 from nextPC base 16 3, q19]
    apply fetchedStep base q19 q23 19 varianceShift e.image e.live rfl (by decide +kernel) rfl
    · rw [shiftVariance q19 e.live]
      change move (d3.setFlags (Flags.shiftFlags .shr .q variance shifted 62 cfU ofU afU d3.flags))
        .r8 shifted (address base 19 + 4#64) = _
      rw [nextPC base 19 4]
    apply fetchedStep base q23 q109 23 ⟨.jcc .ne 84, 2⟩ e.image e.live rfl (by decide +kernel) rfl
    · have zf : q23.flags.zf = false := by
        change (Flags.shiftFlags .shr .q variance shifted 62 cfU ofU afU d3.flags).zf = false
        rw [shiftZF]
        exact beq_eq_false_iff_ne.mpr bad
      have ip : q23.rip + 2#64 + 84#64 = address base 109 := by
        change address base 23 + 2#64 + 84#64 = _
        rw [nextPC base 23 2, nextPC base 25 84]
      simp [step, Cpu.stopped, show q23.ms = none from e.live, Op.lockIllegal, Cc.eval, zf,
        Cpu.setRipChecked, ip, q109, e.canonicalCode 109 (by decide)]
    apply fetchedStep base q109 q114 109 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
      e.image e.live rfl (by decide +kernel) rfl
    · rw [moveStatus q109 e.live]
      change move q109 .rax 2 (address base 109 + 5#64) = _
      rw [nextPC base 109 5]
    apply fetchedStep base q114 t 114 ⟨.ret, 1⟩ e.image e.live rfl (by decide +kernel) rfl
    · exact ret q114 e.live e.canonicalReturn
    exact .done t
  · simp only [referenceMemory, outcome]
    rfl
  · refine ⟨?_, rfl, rfl, e.live, rfl, ?_⟩
    · rw [outcome]
      rfl
    · change (_, _, _, _, _, _) = _
      simp [t, q114, q109, q23, move, Cpu.setFlags, ambient, d3, d2, d1, Cpu.undefBit, q19, q16, q9, q7, q3, compare]
      unfold Flags.shiftFlags
      simp [Flags.fromResult, Flags.sub]

#print axioms variance_overflow_equal

end Quic.PTOPeriod.X86_64

import Requirements.QuicCCAckedX86_64
import Proofs.QuicCCAckedDivision

namespace Quic.CCAcked.X86_64

open X86

set_option linter.unusedSimpArgs false

private theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private theorem fetchedAt {base : Word} {s t u : Cpu} {trace : List TraceEvent} {i : Instr}
    (n : Nat) (image : memoryImage base s.mem = bytes) (running : s.ms = none)
    (pc : s.rip = relativeAddress base n) (decoded : decode (bytes.drop n) = some i)
    (next : step i s = t) (tail : Fetched base t trace u) :
    Fetched base s (observe s i :: trace) u := by
  apply Fetched.next running
  · have delta : ((relativeAddress base n) - base).toNat = n % 2^64 := by
      rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
      exact BitVec.toNat_ofNat _ _
    unfold fetch
    rw [image, pc, delta]
    by_cases h : n < 2^64
    · simpa [Nat.mod_eq_of_lt h] using decoded
    · have large : n ≥ bytes.length := by unfold bytes; simp at *; omega
      rw [List.drop_eq_nil_of_le large] at decoded
      contradiction
  · rw [next]
    exact tail

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
private theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
private theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

private theorem stableImage (base p value : Word) (m : Mem) (image : memoryImage base m = bytes)
    (apart : Apart base bytes.length p 8) : memoryImage base (m.writeSize .q p value) = bytes := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i bound j hj))

private theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Word) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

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


private abbrev readReg (s : Cpu) (r : GPR) : Word := s.regs.get r

private def atPC (base : Word) (off : Nat) (s : Cpu) : Cpu :=
  { s with rip := relativeAddress base off }

private def advance (n : Nat) (s : Cpu) : Cpu :=
  { s with rip := s.rip + BitVec.ofNat 64 n }

private def writeReg (s : Cpu) (r : GPR) (v : Word) : Cpu :=
  { s with regs := s.regs.set r v }

private def put (base : Word) (off : Nat) (s : Cpu) (r : GPR) (v : Word) : Cpu :=
  atPC base off (writeReg s r v)

private def putFlags (s : Cpu) (f : Flags) : Cpu := { s with flags := f }

private def ins (n : Nat) : Instr :=
  (decode (bytes.drop n)).getD ⟨.ret, 1⟩

private def pureAt (base : Word) (off : Nat) : TraceEvent :=
  (relativeAddress base off, none, none)

private def readAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, some (a, 8), none)

private def writeAt (base : Word) (off : Nat) (a : Word) : TraceEvent :=
  (relativeAddress base off, none, some (a, 8))

private theorem replayOne (base : Word) (s t : Cpu) (n : Nat)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base n) (decoded : decode (bytes.drop n) = some (ins n))
    (event : observe s (ins n) = ev) (exec : step (ins n) s = t) :
    Fetched base s [ev] t := by
  rw [← event]
  exact fetchedAt n image live pc decoded exec (.done _)

private theorem fetchedJoin {base : Word} {s t u : Cpu} {a b : List TraceEvent}
    (h : Fetched base s a t) (h' : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private theorem advanceAt (base : Word) (n len : Nat) (s : Cpu) (pc : s.rip = relativeAddress base n) :
    advance len s = atPC base (n + len) s := by
  simp only [advance, atPC, pc, relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem jumpAt (base : Word) (n len dest : Nat) (disp : Word) (s : Cpu)
    (pc : s.rip = relativeAddress base n)
    (hn : BitVec.ofNat 64 n + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 dest) :
    { s with rip := s.rip + BitVec.ofNat 64 len + disp } = atPC base dest s := by
  have summed := congrArg (fun v => base + v) hn
  simp only [atPC, pc, relativeAddress, BitVec.add_assoc]
  have reduced := by simpa only [BitVec.add_assoc] using summed
  rw [reduced]

private theorem movMem (s : Cpu) (d b : GPR) (disp : Word) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      advance n (writeReg s d (s.mem.readSize .q (readReg s b + disp))) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, advance, writeReg,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, allOnes]

private theorem movReg (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg b), n⟩ s = advance n (writeReg s d (readReg s b)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.getReg, advance, writeReg,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, allOnes]

private theorem movSmall (s : Cpu) (d : GPR) (v : Word) (n : Nat) (live : s.ms = none)
    (valid : v.toNat < 2 ^ 32) :
    step ⟨.mov .d (.reg d) (.imm v), n⟩ s = advance n (writeReg s d v) := by
  have trunc : Value.trunc .d v = v := by
    apply BitVec.eq_of_toNat_eq
    change v.toNat &&& (2 ^ 32 - 1) = v.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt valid]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, advance, writeReg, Value.writeView, trunc]

private theorem cmpMem (s : Cpu) (d b : GPR) (disp : Word) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      advance n (putFlags s (Flags.sub .q (readReg s d)
        (s.mem.readSize .q (readReg s b + disp)) s.flags)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes, advance, putFlags]

private theorem cmpReg (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg d) (.reg b), n⟩ s =
      advance n (putFlags s (Flags.sub .q (readReg s d) (readReg s b) s.flags)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes, advance, putFlags]

private theorem jccStep (s : Cpu) (cc : Cc) (len : Nat) (disp : Word) (live : s.ms = none)
    (ok : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s =
      { s with rip := if cc.eval s.flags then s.rip + BitVec.ofNat 64 len + disp
                      else s.rip + BitVec.ofNat 64 len } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, ok, Cpu.setRip]
  split <;> rfl

private theorem branchAt (base : Word) (s : Cpu) (cc : Cc) (off len dest : Nat) (disp : Word)
    (live : s.ms = none) (pc : s.rip = relativeAddress base off)
    (hn : BitVec.ofNat 64 off + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 dest)
    (can : canonical (relativeAddress base dest) = true) :
    step ⟨.jcc cc disp, len⟩ s = atPC base (if cc.eval s.flags then dest else off + len) s := by
  have jump := jumpAt base off len dest disp s pc hn
  have target : s.rip + BitVec.ofNat 64 len + disp = relativeAddress base dest :=
    congrArg Cpu.rip jump
  rw [jccStep s cc len disp live (by rw [target]; exact can)]
  by_cases h : cc.eval s.flags
  · simp only [if_pos h]
    exact jump
  · simp only [if_neg h]
    exact advanceAt base off len s pc

private theorem truncIdem (sz : Size) (v : Word) : Value.trunc sz (Value.trunc sz v) = Value.trunc sz v := by
  cases sz <;> simp [Value.trunc, BitVec.and_assoc]

private theorem testReg (s : Cpu) (sz : Size) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .test sz (.reg r) (.reg r), n⟩ s =
      let (af, t) := s.undefBit
      advance n (putFlags t (Flags.logic sz (Value.trunc sz (readReg s r)) af s.flags)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, advance, putFlags,
    truncIdem]

private theorem zeroFlags (sz : Size) (f : Flags) (v : Word) (af : Bool) :
    (Flags.logic sz (Value.trunc sz v) af f).zf = (Value.trunc sz v == 0) := by
  simp [Flags.logic, Flags.fromResult, Value.isZero, truncIdem]

private theorem clearReg (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), n⟩ s =
      let (af, t) := s.undefBit
      advance n (writeReg (putFlags t (Flags.logic .d 0 af s.flags)) r 0) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, advance, putFlags,
    Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView, Size.mask, writeReg]

private theorem retStep (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]


private def flagsAt (base : Word) (n : Nat) (s : Cpu) (f : Flags) : Cpu :=
  atPC base n (putFlags s f)

private theorem cmpLe (a b : Word) (f : Flags) :
    Cc.be.eval (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval, carry, zero]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.le_of_lt h]
  · by_cases eq : a = b
    · simp [eq]
    · have ne : a.toNat ≠ b.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
      simp [h, eq, show ¬ a.toNat ≤ b.toNat by omega]

private theorem cmpLt (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := carry a b f

private theorem cmpGe (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (¬ b.toNat ≤ a.toNat) := by
  rw [cmpLt]
  by_cases h : a.toNat < b.toNat
  · have hn := Nat.not_le_of_gt h
    simp only [h, hn, not_false_eq_true]
  · have he := Nat.le_of_not_gt h
    simp only [h, he, not_true_eq_false]

private theorem advancePut (base : Word) (off len : Nat) (s : Cpu) (r : GPR) (v : Word)
    (pc : s.rip = relativeAddress base off) :
    advance len (writeReg s r v) = put base (off + len) s r v :=
  advanceAt base off len (writeReg s r v) pc

private theorem advanceFlags (base : Word) (off len : Nat) (s : Cpu) (v : Flags)
    (pc : s.rip = relativeAddress base off) :
    advance len (putFlags s v) = flagsAt base (off + len) s v :=
  advanceAt base off len (putFlags s v) pc

private def RFrame (s t : Cpu) : Prop :=
  ambient t = ambient s ∧ t.regs.rsp = s.regs.rsp ∧
  ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r9 →
    t.regs.get r = s.regs.get r

private theorem RFrame.trans {s t u : Cpu} (a : RFrame s t) (b : RFrame t u) : RFrame s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun r ha hc hd hs h8 h9 =>
    (b.2.2 r ha hc hd hs h8 h9).trans (a.2.2 r ha hc hd hs h8 h9)⟩

private def booted (base : Word) (s : Cpu) : Cpu :=
  let a := put base 3 s .rax (sent s)
  let b := flagsAt base 7 a (Flags.sub .q (sent s) (before s).recovery s.flags)
  atPC base (if outsideRecovery (before s) (sent s) then 9 else 88) b

private theorem execBoot (base : Word) (s : Cpu) (e : Entry base s) :
    Fetched base s [readAt base 0 (sentPtr s), readAt base 3 (cc s + recoveryOffset),
      pureAt base 7] (booted base s) := by
  let a := put base 3 s .rax (sent s)
  let b := flagsAt base 7 a (Flags.sub .q (sent s) (before s).recovery s.flags)
  have pc : s.rip = relativeAddress base 0 := by simpa [relativeAddress] using e.pc
  have h1 : Fetched base s [readAt base 0 (sentPtr s)] a := by
    apply replayOne base s a 0 e.image e.running pc (by decide +kernel)
    · have h : ins 0 = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
      rw [h]
      simp [observe, Ea.addr, Ea.offset, readAt, sentPtr, pc, Regs.get]
    · change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = _
      rw [movMem s .rax .rsi 0 3 e.running]
      change advance 3 (writeReg s .rax (s.mem.readSize .q (s.regs.rsi + 0#64))) = a
      simpa only [BitVec.add_zero] using advancePut base 0 3 s .rax (sent s) pc
  have h2 : Fetched base a [readAt base 3 (cc s + recoveryOffset)] b := by
    apply replayOne base a b 3 e.image e.running rfl (by decide +kernel)
    · have h : ins 3 = ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
      rw [h]
      simp [observe, Ea.addr, Ea.offset, readAt, recoveryOffset, cc, a, put, atPC, writeReg, Regs.get, Regs.set]
    · change step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ a = _
      rw [cmpMem a .rax .rdi 16 4 e.running]
      exact advanceFlags base 3 4 a (Flags.sub .q (sent s) (before s).recovery s.flags) rfl
  have h3 : Fetched base b [pureAt base 7] (booted base s) := by
    apply replayOne base b _ 7 e.image e.running rfl (by decide +kernel)
    · rfl
    · change step ⟨.jcc .be 79, 2⟩ b = _
      rw [branchAt base b .be 7 2 88 79 e.running rfl (by decide) (e.canonicalCode 88 (by decide))]
      change atPC base (if Cc.be.eval (Flags.sub .q (sent s) (before s).recovery s.flags) then 88 else 9) b = _
      rw [cmpLe]
      by_cases epoch : outsideRecovery (before s) (sent s)
      · have nole := Nat.not_le_of_gt (show (before s).recovery.toNat < (sent s).toNat from epoch)
        simp only [booted, if_pos epoch, nole, decide_false, Bool.false_eq_true, if_false] <;> rfl
      · have le := Nat.le_of_not_gt (show ¬ (before s).recovery.toNat < (sent s).toNat from epoch)
        simp only [booted, if_neg epoch, le, decide_true, if_true] <;> rfl
  exact fetchedJoin h1 (fetchedJoin h2 h3)

private def readGrowth (base : Word) (s : Cpu) : Cpu :=
  let a := put base 12 s .rax (ackedSize s)
  let b := put base 15 a .r8 (before s).window
  let c := flagsAt base 19 b (Flags.sub .q (before s).window (before s).threshold s.flags)
  atPC base (if avoidance (before s) then 21 else 80) c

private theorem execReadGrowth (base : Word) (s : Cpu)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 9)
    (can : canonical (relativeAddress base 80) = true) :
    Fetched base s [readAt base 9 (sizePtr s), readAt base 12 (cc s + windowOffset),
      readAt base 15 (cc s + thresholdOffset), pureAt base 19] (readGrowth base s) := by
  let a := put base 12 s .rax (ackedSize s)
  let b := put base 15 a .r8 (before s).window
  let c := flagsAt base 19 b (Flags.sub .q (before s).window (before s).threshold s.flags)
  have h1 : Fetched base s [readAt base 9 (sizePtr s)] a := by
    apply replayOne base s a 9 image live pc (by decide +kernel)
    · have h : ins 9 = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ := rfl
      rw [h]
      simp [observe, Ea.addr, Ea.offset, readAt, sizePtr, pc, Regs.get]
    · change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ s = _
      rw [movMem s .rax .rdx 0 3 live]
      change advance 3 (writeReg s .rax (s.mem.readSize .q (s.regs.rdx + 0#64))) = a
      simpa only [BitVec.add_zero] using advancePut base 9 3 s .rax (ackedSize s) pc
  have h2 : Fetched base a [readAt base 12 (cc s + windowOffset)] b := by
    apply replayOne base a b 12 image live rfl (by decide +kernel)
    · have h : ins 12 = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ := rfl
      rw [h]
      simp [observe, Ea.addr, Ea.offset, readAt, windowOffset, cc, a, put, atPC, writeReg, Regs.get, Regs.set]
    · change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ a = _
      rw [movMem a .r8 .rdi 0 3 live]
      exact advancePut base 12 3 a .r8 (before s).window rfl
  have h3 : Fetched base b [readAt base 15 (cc s + thresholdOffset)] c := by
    apply replayOne base b c 15 image live rfl (by decide +kernel)
    · have h : ins 15 = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
      rw [h]
      simp [observe, Ea.addr, Ea.offset, readAt, thresholdOffset, cc, a, b, put, atPC, writeReg, Regs.get, Regs.set]
    · change step ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ b = _
      rw [cmpMem b .r8 .rdi 8 4 live]
      exact advanceFlags base 15 4 b (Flags.sub .q (before s).window (before s).threshold s.flags) rfl
  have h4 : Fetched base c [pureAt base 19] (readGrowth base s) := by
    apply replayOne base c _ 19 image live rfl (by decide +kernel)
    · rfl
    · change step ⟨.jcc .b 59, 2⟩ c = _
      rw [branchAt base c .b 19 2 80 59 live rfl (by decide) can]
      change atPC base (if Cc.b.eval (Flags.sub .q (before s).window (before s).threshold s.flags) then 80 else 21) c = _
      rw [cmpGe]
      by_cases avoid : avoidance (before s)
      · have h : (before s).threshold.toNat ≤ (before s).window.toNat := avoid
        simp only [readGrowth, if_pos avoid, h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] <;> rfl
      · have h : ¬ (before s).threshold.toNat ≤ (before s).window.toNat := avoid
        simp only [readGrowth, if_neg avoid, h, not_false_eq_true, decide_true, if_true] <;> rfl
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 h4))

private theorem bootFrame (base : Word) (s : Cpu) : RFrame s (booted base s) := by
  refine ⟨?_, rfl, ?_⟩
  · cases s.flags
    rfl
  · intro r a c d si e f
    cases r <;> simp_all [booted, atPC, flagsAt, putFlags, put, writeReg, Regs.get, Regs.set]

private theorem growthFrame (base : Word) (s : Cpu) : RFrame s (readGrowth base s) := by
  refine ⟨?_, rfl, ?_⟩
  · cases s.flags
    rfl
  · intro r a c d si e f
    cases r <;> simp_all [readGrowth, atPC, flagsAt, putFlags, put, writeReg, Regs.get, Regs.set]


private theorem smallTrunc (v : Word) (h : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

private def addQ (s : Cpu) (r : GPR) (v : Word) : Cpu :=
  writeReg (putFlags s (Flags.add .q (readReg s r) v s.flags)) r (readReg s r + v)

private def subQ (s : Cpu) (r : GPR) (v : Word) : Cpu :=
  writeReg (putFlags s (Flags.sub .q (readReg s r) v s.flags)) r (readReg s r - v)

private theorem addRegisterQ (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.reg r), n⟩ s = advance n (addQ s d (readReg s r)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Value.writeView,
    Value.trunc, Size.mask, allOnes, Flags.addResult, advance, addQ, putFlags, writeReg]

private theorem addOneQ (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm 1), n⟩ s = advance n (addQ s r 1) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Value.writeView,
    Value.trunc, Size.mask, allOnes, Flags.addResult, advance, addQ, putFlags, writeReg]

private theorem subRegisterQ (s : Cpu) (d r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg d) (.reg r), n⟩ s = advance n (subQ s d (readReg s r)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.writeOperand, Value.writeView,
    Value.trunc, Size.mask, allOnes, Flags.subResult, advance, subQ, putFlags, writeReg]

private def counterDown (s : Cpu) (k : Nat) : Cpu :=
  writeReg (putFlags s (Flags.sub .d (readReg s .rcx) 1 s.flags)) .rcx (BitVec.ofNat 64 k)

private theorem decCounter (s : Cpu) (n k : Nat) (live : s.ms = none) (bound : k < 64)
    (count : s.regs.rcx = BitVec.ofNat 64 (k + 1)) :
    step ⟨.bin .sub .d (.reg .rcx) (.imm 1), n⟩ s = advance n (counterDown s k) := by
  have small : Value.trunc .d s.regs.rcx = s.regs.rcx :=
    smallTrunc _ (by rw [count, BitVec.toNat_ofNat]; omega)
  have diff : s.regs.rcx - 1#64 = BitVec.ofNat 64 k := by
    rw [count, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have smallK : Value.trunc .d (BitVec.ofNat 64 k) = BitVec.ofNat 64 k :=
    smallTrunc _ (by rw [BitVec.toNat_ofNat]; omega)
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, small, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
    Cpu.writeOperand, Value.writeView, Flags.subResult, advance, counterDown, putFlags, writeReg,
    show Value.trunc .d 1#64 = 1#64 by rfl, diff, smallK]

private def shifted (s : Cpu) (k : ShiftKind) (r : GPR) (n : Nat) : Cpu :=
  let a := readReg s r
  let v := if k = .shl then a <<< n else a >>> n
  if n = 0 then writeReg s r v
  else
    let (cf, s) := s.undefBit
    let (ofl, s) := s.undefBit
    let (af, s) := s.undefBit
    writeReg (putFlags s (Flags.shiftFlags k .q a v n cf ofl af s.flags)) r v

private theorem shiftImmOne (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg r) (.imm8 1), n⟩ s = advance n (shifted s .shl r 1) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.trunc, Size.mask, allOnes,
    Value.writeView, advance, shifted, writeReg, putFlags, Flags.shiftCount]

private theorem clCount (s : Cpu) (k : Nat) (bound : k < 64)
    (count : s.regs.rcx = BitVec.ofNat 64 k) :
    Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = k := by
  have k8 : k < 2 ^ 8 := by omega
  have k64 : k < 2 ^ 64 := by omega
  simp only [Flags.shiftCount, Size.bits, Cpu.getReg, Regs.get, Value.trunc, Size.mask, false_or,
    Bool.false_eq_true, if_false, count, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change (k % 2 ^ 64 &&& 255) % 2 ^ 8 % 64 = k
  rw [Nat.mod_eq_of_lt k64, show (255 : Nat) = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt k8]
  rw [Nat.mod_eq_of_lt k8]
  exact Nat.mod_eq_of_lt bound

private theorem shiftCL (s : Cpu) (kind : ShiftKind) (r : GPR) (n k : Nat)
    (live : s.ms = none) (bound : k < 64) (count : s.regs.rcx = BitVec.ofNat 64 k)
    (kindOK : kind = .shl ∨ kind = .shr) :
    step ⟨.shift kind .q (.reg r) .cl, n⟩ s = advance n (shifted s kind r k) := by
  have h : Flags.shiftCount .q (BitVec.setWidth 8 (s.regs.get .rcx) &&& 255#8) = k := by
    simpa [Cpu.getReg, Value.trunc, Size.mask, BitVec.setWidth_and] using clCount s k bound count
  rcases kindOK with rfl | rfl <;>
    by_cases hk : k = 0 <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, h, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.trunc, Size.mask, allOnes,
      Value.writeView, advance, shifted, writeReg, putFlags, hk]


private def tested (s : Cpu) (sz : Size) (r : GPR) : Cpu :=
  let (af, t) := s.undefBit
  putFlags t (Flags.logic sz (Value.trunc sz (readReg s r)) af s.flags)

private theorem testedZF (s : Cpu) (sz : Size) (r : GPR) :
    (tested s sz r).flags.zf = (Value.trunc sz (readReg s r) == 0) :=
  zeroFlags _ _ _ _

private theorem testedDF (s : Cpu) (sz : Size) (r : GPR) :
    (tested s sz r).flags.df = s.flags.df := by
  simp [tested, putFlags, Flags.logic, Flags.fromResult, Cpu.undefBit, Oracle.draw]

set_option maxHeartbeats 1000000 in
private theorem clearAt (base : Word) (off n : Nat) (s : Cpu) (r : GPR)
    (live : s.ms = none) (pc : s.rip = relativeAddress base off) :
    step ⟨.bin .xor .d (.reg r) (.reg r), n⟩ s =
      let (af, t) := s.undefBit
      put base (off + n) (putFlags t (Flags.logic .d 0 af s.flags)) r 0 := by
  rw [clearReg s r n live]
  exact advanceAt base off n _ pc


private theorem shiftedRegs (s : Cpu) (kind : ShiftKind) (r : GPR) (n : Nat) :
    (shifted s kind r n).regs =
      s.regs.set r (if kind = .shl then readReg s r <<< n else readReg s r >>> n) := by
  by_cases h : n = 0 <;> simp [shifted, h, writeReg, putFlags, Cpu.undefBit, Oracle.draw]

private theorem shiftedMem (s : Cpu) (kind : ShiftKind) (r : GPR) (n : Nat) :
    (shifted s kind r n).mem = s.mem := by
  by_cases h : n = 0 <;> simp [shifted, h, writeReg, putFlags, Cpu.undefBit, Oracle.draw]

private theorem shiftedPc (s : Cpu) (kind : ShiftKind) (r : GPR) (n : Nat) :
    (shifted s kind r n).rip = s.rip := by
  by_cases h : n = 0 <;> simp [shifted, h, writeReg, putFlags, Cpu.undefBit, Oracle.draw]

private theorem shiftedLive (s : Cpu) (kind : ShiftKind) (r : GPR) (n : Nat) :
    (shifted s kind r n).ms = s.ms := by
  by_cases h : n = 0 <;> simp [shifted, h, writeReg, putFlags, Cpu.undefBit, Oracle.draw]

private theorem shiftedAmbient (s : Cpu) (kind : ShiftKind) (r : GPR) (n : Nat) :
    ambient (shifted s kind r n) = ambient s := by
  have preserve (a v : Word) (cf ofl af : Bool) :
      (Flags.shiftFlags kind .q a v n cf ofl af s.flags).df = s.flags.df := by
    unfold Flags.shiftFlags
    rfl
  by_cases h : n = 0 <;>
    simp [shifted, h, writeReg, putFlags, ambient, Cpu.undefBit, Oracle.draw, preserve]

private def loopHead := [43, 46, 49, 52, 55, 58]
private def loopSubtract := [60, 63, 66, 69]
private def loopBack := [73, 75]

private def loopCmp (base : Word) (s : Cpu) (k : Nat) : Cpu :=
  let a := atPC base 46 (counterDown s k)
  let b := atPC base 49 (shifted a .shl .rsi 1)
  let c := put base 52 b .r9 b.regs.rax
  let d := atPC base 55 (shifted c .shr .r9 k)
  flagsAt base 58 d (Flags.sub .q d.regs.r9 d.regs.r8 d.flags)

private def shiftRemainder (base : Word) (v : Cpu) (k : Nat) : Cpu :=
  let a := atPC base 60 v
  let b := put base 63 a .r9 a.regs.r8
  let c := atPC base 66 (shifted b .shl .r9 k)
  let d := atPC base 69 (subQ c .rax c.regs.r9)
  atPC base 73 (addQ d .rsi 1)

private def finishDigit (base : Word) (s : Cpu) (k : Nat) : Cpu :=
  let v := loopCmp base s k
  let a := if s.regs.r8.toNat ≤ (s.regs.rax >>> k).toNat then shiftRemainder base v k
           else atPC base 73 v
  atPC base (if k = 0 then 77 else 43) (tested a .d .rcx)

private def LoopFrame (s t : Cpu) : Prop :=
  RFrame s t ∧ t.mem = s.mem ∧ t.ms = s.ms ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.r8 = s.regs.r8

private theorem LoopFrame.trans {s t u : Cpu} (a : LoopFrame s t) (b : LoopFrame t u) :
    LoopFrame s u := ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

private theorem memCmp (base : Word) (s : Cpu) (k : Nat) :
    (loopCmp base s k).mem = s.mem := by
  simp [loopCmp, flagsAt, atPC, put, putFlags, writeReg, shiftedMem, counterDown]

private theorem liveCmp (base : Word) (s : Cpu) (k : Nat) :
    (loopCmp base s k).ms = s.ms := by
  simp [loopCmp, flagsAt, atPC, put, putFlags, writeReg, shiftedLive, counterDown]

private theorem loopInputs (base : Word) (s : Cpu) (k : Nat) :
    let t := loopCmp base s k
    t.regs.rcx = BitVec.ofNat 64 k ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.rax = s.regs.rax ∧
      t.regs.rsi = s.regs.rsi <<< (1 : Nat) ∧ t.regs.r9 = s.regs.rax >>> k := by
  simp [loopCmp, counterDown, flagsAt, atPC, put, putFlags, writeReg,
    shiftedRegs, Regs.get, Regs.set]

private theorem cmpResult (base : Word) (s : Cpu) (k : Nat) :
    Cc.b.eval (loopCmp base s k).flags = decide ((s.regs.rax >>> k).toNat < s.regs.r8.toNat) := by
  have hc := loopInputs base s k
  change Cc.b.eval (Flags.sub .q (loopCmp base s k).regs.r9 (loopCmp base s k).regs.r8 _) = _
  rw [cmpLt, hc.2.2.2.2, hc.2.1]

private theorem execLoopCmp (base : Word) (s : Cpu) (k : Nat) (bound : k < 64)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 43) (counter : s.regs.rcx = BitVec.ofNat 64 (k + 1)) :
    Fetched base s ([43, 46, 49, 52, 55].map (pureAt base)) (loopCmp base s k) := by
  let a := atPC base 46 (counterDown s k)
  let b := atPC base 49 (shifted a .shl .rsi 1)
  let c := put base 52 b .r9 b.regs.rax
  let d := atPC base 55 (shifted c .shr .r9 k)
  let v := loopCmp base s k
  have h1 : Fetched base s [pureAt base 43] a := by
    apply replayOne base s a 43 image live pc (by decide +kernel)
    · have h : ins 43 = ⟨.bin .sub .d (.reg .rcx) (.imm 1), 3⟩ := rfl
      simp [h, observe, pureAt, pc]
    · change step ⟨.bin .sub .d (.reg .rcx) (.imm 1), 3⟩ s = _
      rw [decCounter s 3 k live bound counter]
      exact advanceAt base 43 3 (counterDown s k) pc
  have h2 : Fetched base a [pureAt base 46] b := by
    apply replayOne base a b 46 image live rfl (by decide +kernel)
    · rfl
    · change step ⟨.shift .shl .q (.reg .rsi) (.imm8 1), 3⟩ a = _
      rw [shiftImmOne a .rsi 3 live]
      exact advanceAt base 46 3 (shifted a .shl .rsi 1) (by rw [shiftedPc]; rfl)
  have bMem : b.mem = s.mem := shiftedMem a .shl .rsi 1
  have bLive : b.ms = none := (shiftedLive a .shl .rsi 1).trans live
  have h3 : Fetched base b [pureAt base 49] c := by
    apply replayOne base b c 49 (bMem ▸ image) bLive rfl (by decide +kernel)
    · rfl
    · change step ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ b = _
      rw [movReg b .r9 .rax 3 bLive]
      exact advancePut base 49 3 b .r9 b.regs.rax rfl
  have cCount : c.regs.rcx = BitVec.ofNat 64 k := by
    simp [c, b, a, atPC, put, writeReg, counterDown, shiftedRegs, Regs.set]
  have h4 : Fetched base c [pureAt base 52] d := by
    apply replayOne base c d 52 (bMem ▸ image) bLive rfl (by decide +kernel)
    · rfl
    · change step ⟨.shift .shr .q (.reg .r9) .cl, 3⟩ c = _
      rw [shiftCL c .shr .r9 3 k bLive bound cCount (.inr rfl)]
      exact advanceAt base 52 3 (shifted c .shr .r9 k) (by rw [shiftedPc]; rfl)
  have dMem : d.mem = s.mem := (shiftedMem c .shr .r9 k).trans bMem
  have dLive : d.ms = none := (shiftedLive c .shr .r9 k).trans bLive
  have h5 : Fetched base d [pureAt base 55] v := by
    apply replayOne base d v 55 (dMem ▸ image) dLive rfl (by decide +kernel)
    · rfl
    · change step ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩ d = _
      rw [cmpReg d .r9 .r8 3 dLive]
      exact advanceFlags base 55 3 d _ rfl
  exact fetchedJoin h1 (fetchedJoin h2 (fetchedJoin h3 (fetchedJoin h4 h5)))

private theorem loopDigit (base : Word) (s : Cpu) (k : Nat) (bound : k < 64)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 43) (counter : s.regs.rcx = BitVec.ofNat 64 (k + 1))
    (can : ∀ off, off < bytes.length → canonical (relativeAddress base off) = true) :
    Fetched base s ((loopHead ++
      (if s.regs.r8.toNat ≤ (s.regs.rax >>> k).toNat then loopSubtract else []) ++
      loopBack).map (pureAt base)) (finishDigit base s k) := by
  let v := loopCmp base s k
  have initial := execLoopCmp base s k bound image live pc counter
  have vImage : memoryImage base v.mem = bytes := memCmp base s k ▸ image
  have vLive : v.ms = none := (liveCmp base s k).trans live
  have countV : v.regs.rcx = BitVec.ofNat 64 k := (loopInputs base s k).1
  have last (a : Cpu) (ha : a.rip = relativeAddress base 73)
      (hi : memoryImage base a.mem = bytes) (hl : a.ms = none)
      (hn : a.regs.rcx = BitVec.ofNat 64 k) :
      Fetched base a (loopBack.map (pureAt base))
        (atPC base (if k = 0 then 77 else 43) (tested a .d .rcx)) := by
    let t := atPC base 75 (tested a .d .rcx)
    have h1 : Fetched base a [pureAt base 73] t := by
      apply replayOne base a t 73 hi hl ha (by decide +kernel)
      · simp [show ins 73 = ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩ from rfl, observe, pureAt, ha]
      · change step ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩ a = _
        rw [testReg a .d .rcx 2 hl]
        exact advanceAt base 73 2 (tested a .d .rcx) ha
    have h2 : Fetched base t [pureAt base 75]
        (atPC base (if k = 0 then 77 else 43) (tested a .d .rcx)) := by
      apply replayOne base t _ 75 hi hl rfl (by decide +kernel)
      · rfl
      · change step ⟨.jcc .ne (-34), 2⟩ t = _
        rw [branchAt base t .ne 75 2 43 (-34) hl rfl (by decide) (can 43 (by decide))]
        have condition : Cc.ne.eval t.flags = decide (k ≠ 0) := by
          change (!(tested a .d .rcx).flags.zf) = _
          rw [testedZF, show readReg a .rcx = _ from hn, smallTrunc _ (by rw [BitVec.toNat_ofNat]; omega)]
          have hzero : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
            constructor
            · intro he
              have bits := congrArg BitVec.toNat he
              simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at bits
              omega
            · rintro rfl
              rfl
          by_cases hk : k = 0 <;> simp [hzero, hk]
        rw [condition]
        by_cases hk : k = 0 <;> simp [hk, t, atPC]
    exact fetchedJoin h1 h2
  by_cases take : s.regs.r8.toNat ≤ (s.regs.rax >>> k).toNat
  · let a := atPC base 60 v
    let b := put base 63 a .r9 a.regs.r8
    let c := atPC base 66 (shifted b .shl .r9 k)
    let d := atPC base 69 (subQ c .rax c.regs.r9)
    let f := shiftRemainder base v k
    have h1 : Fetched base v [pureAt base 58] a := by
      apply replayOne base v a 58 vImage vLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.jcc .b 13, 2⟩ v = _
        rw [branchAt base v .b 58 2 73 13 vLive rfl (by decide) (can 73 (by decide))]
        rw [show Cc.b.eval v.flags = _ from cmpResult base s k]
        simp only [decide_eq_true_eq, if_neg (Nat.not_lt_of_ge take)]
        rfl
    have h2 : Fetched base a [pureAt base 60] b := by
      apply replayOne base a b 60 vImage vLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ a = _
        rw [movReg a .r9 .r8 3 vLive]
        exact advancePut base 60 3 a .r9 a.regs.r8 rfl
    have h3 : Fetched base b [pureAt base 63] c := by
      apply replayOne base b c 63 vImage vLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.shift .shl .q (.reg .r9) .cl, 3⟩ b = _
        rw [shiftCL b .shl .r9 3 k vLive bound countV (.inl rfl)]
        exact advanceAt base 63 3 (shifted b .shl .r9 k) (by rw [shiftedPc]; rfl)
    have cImage : memoryImage base c.mem = bytes := shiftedMem b .shl .r9 k ▸ vImage
    have cLive : c.ms = none := (shiftedLive b .shl .r9 k).trans vLive
    have h4 : Fetched base c [pureAt base 66] d := by
      apply replayOne base c d 66 cImage cLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩ c = _
        rw [subRegisterQ c .rax .r9 3 cLive]
        exact advanceAt base 66 3 (subQ c .rax c.regs.r9) rfl
    have h5 : Fetched base d [pureAt base 69] f := by
      apply replayOne base d f 69 cImage cLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩ d = _
        rw [addOneQ d .rsi 4 cLive]
        exact advanceAt base 69 4 (addQ d .rsi 1) rfl
    have fCount : f.regs.rcx = BitVec.ofNat 64 k := by
      simpa [f, shiftRemainder, atPC, put, writeReg, putFlags, addQ, subQ, shiftedRegs,
        Regs.set] using countV
    have ending := last f rfl cImage cLive fCount
    simpa only [finishDigit, if_pos take, loopHead, loopSubtract, loopBack, List.map_append]
      using fetchedJoin initial (fetchedJoin h1 (fetchedJoin h2
        (fetchedJoin h3 (fetchedJoin h4 (fetchedJoin h5 ending)))))
  · let a := atPC base 73 v
    have skip := Nat.lt_of_not_ge take
    have h1 : Fetched base v [pureAt base 58] a := by
      apply replayOne base v a 58 vImage vLive rfl (by decide +kernel)
      · rfl
      · change step ⟨.jcc .b 13, 2⟩ v = _
        rw [branchAt base v .b 58 2 73 13 vLive rfl (by decide) (can 73 (by decide))]
        rw [show Cc.b.eval v.flags = _ from cmpResult base s k]
        simp only [decide_eq_true_eq, if_pos skip]
        rfl
    have ending := last a rfl vImage vLive countV
    simpa only [finishDigit, if_neg take, loopHead, loopBack, List.map_append, List.append_nil]
      using fetchedJoin initial (fetchedJoin h1 ending)

@[local simp] private theorem ambientAt (b : Word) (off : Nat) (s : Cpu) :
    ambient (atPC b off s) = ambient s := rfl

@[local simp] private theorem ambientWrite (s : Cpu) (r : GPR) (w : Word) :
    ambient (writeReg s r w) = ambient s := rfl

@[local simp] private theorem ambientTested (s : Cpu) (sz : Size) (r : GPR) :
    ambient (tested s sz r) = ambient s := by
  simp [tested, putFlags, ambient, Cpu.undefBit, Oracle.draw, Flags.logic, Flags.fromResult]

@[local simp] private theorem ambientSub (s : Cpu) (sz : Size) (v w : Word) :
    ambient (putFlags s (Flags.sub sz v w s.flags)) = ambient s := by
  simp [ambient, putFlags, Flags.sub, Flags.fromResult]

@[local simp] private theorem ambientAdd (s : Cpu) (sz : Size) (v w : Word) :
    ambient (putFlags s (Flags.add sz v w s.flags)) = ambient s := by
  simp [ambient, putFlags, Flags.add, Flags.fromResult]

private theorem digitState (base : Word) (s : Cpu) (k : Nat) :
    let t := finishDigit base s k
    let select := s.regs.r8.toNat ≤ (s.regs.rax >>> k).toNat
    t.rip = relativeAddress base (if k = 0 then 77 else 43) ∧
    t.regs.rcx = BitVec.ofNat 64 k ∧
    t.regs.rax = (if select then s.regs.rax - (s.regs.r8 <<< k) else s.regs.rax) ∧
    t.regs.rsi = (if select then (s.regs.rsi <<< (1 : Nat)) + 1 else s.regs.rsi <<< (1 : Nat)) ∧
    LoopFrame s t := by
  dsimp only
  by_cases take : s.regs.r8.toNat ≤ (s.regs.rax >>> k).toNat
  all_goals
    simp only [finishDigit, take, if_true, if_false]
    refine ⟨rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try
    first
    | rfl
    | solve | simp only [shiftRemainder, loopCmp, put, flagsAt, subQ, addQ, counterDown,
        shiftedAmbient, ambientAt, ambientWrite, ambientTested, ambientSub, ambientAdd]
    | solve | simp [shiftRemainder, loopCmp, atPC, tested, put, flagsAt, subQ, addQ, counterDown,
        putFlags, writeReg, shiftedRegs, shiftedMem, shiftedLive, shiftedAmbient,
        Regs.get, Regs.set, readReg, Cpu.undefBit, Oracle.draw]
  all_goals
    intro r hax hcx hdx hsi h8 h9
    cases r <;> simp_all [shiftRemainder, loopCmp, atPC, tested, put, flagsAt, subQ,
      addQ, counterDown, putFlags, writeReg, shiftedRegs, Regs.get, Regs.set,
      Cpu.undefBit, Oracle.draw]

private theorem runDivision (base : Word) (s : Cpu) (k : Nat) (bound : k < 64)
    (loaded : memoryImage base s.mem = bytes) (running : s.ms = none)
    (pc : s.rip = relativeAddress base 43)
    (count : s.regs.rcx = BitVec.ofNat 64 (k + 1))
    (can : ∀ off, off < bytes.length → canonical (relativeAddress base off) = true) :
    ∃ t, Fetched base s
      ((divisionSites loopHead loopSubtract loopBack s.regs.r8 (k + 1) (s.regs.rax)).map (pureAt base)) t ∧
      t.rip = relativeAddress base 77 ∧
      t.regs.rsi = divideWords (s.regs.r8) (k + 1) (s.regs.rsi) (s.regs.rax) ∧ LoopFrame s t := by
  induction k generalizing s with
  | zero =>
    have h := loopDigit base s 0 bound loaded running pc count can
    obtain ⟨hpc, _, _, hq, frame⟩ := digitState base s 0
    refine ⟨finishDigit base s 0, ?_, hpc, ?_, frame⟩
    · by_cases select : (s.regs.r8).toNat ≤ (s.regs.rax >>> (0 : Nat)).toNat
      · simpa only [divisionSites, if_pos select, List.append_nil] using h
      · simpa only [divisionSites, if_neg select, List.append_nil] using h
    · by_cases select : (s.regs.r8).toNat ≤ (s.regs.rax >>> (0 : Nat)).toNat
      · simpa only [divideWords, if_pos select] using hq
      · simpa only [divideWords, if_neg select] using hq
  | succ k ih =>
    let t := finishDigit base s (k + 1)
    have step := loopDigit base s (k + 1) bound loaded running pc count can
    obtain ⟨hpc, hn, hr, hq, frame⟩ := digitState base s (k + 1)
    change LoopFrame s t at frame
    change t.regs.rax = (if (s.regs.r8).toNat ≤ (s.regs.rax >>> (k + 1)).toNat then
      s.regs.rax - (s.regs.r8 <<< (k + 1)) else s.regs.rax) at hr
    change t.regs.rsi = (if (s.regs.r8).toNat ≤ (s.regs.rax >>> (k + 1)).toNat then
      (s.regs.rsi <<< (1 : Nat)) + 1 else s.regs.rsi <<< (1 : Nat)) at hq
    obtain ⟨u, path, endPC, result, finalFrame⟩ := ih t (by omega)
      (frame.2.1 ▸ loaded) (frame.2.2.1 ▸ running) (by simpa using hpc) hn
    refine ⟨u, ?_, endPC, ?_, frame.trans finalFrame⟩
    · have total := fetchedJoin step path
      have hd : t.regs.r8 = s.regs.r8 := frame.2.2.2.2
      by_cases select : (s.regs.r8).toNat ≤ (s.regs.rax >>> (k + 1)).toNat
      · simpa only [divisionSites, if_pos select, hd, hr, List.map_append, List.append_assoc]
          using total
      · simpa only [divisionSites, if_neg select, hd, hr, List.append_nil, List.map_append, List.append_assoc]
          using total
    · have hd : t.regs.r8 = s.regs.r8 := frame.2.2.2.2
      by_cases select : (s.regs.r8).toNat ≤ (s.regs.rax >>> (k + 1)).toNat
      · simpa only [divideWords, if_pos select, hd, hr, hq] using result
      · simpa only [divideWords, if_neg select, hd, hr, hq] using result


private def cleared (s : Cpu) (r : GPR) : Cpu :=
  let (af, t) := s.undefBit
  writeReg (putFlags t (Flags.logic .d 0 af s.flags)) r 0

private def returned (s : Cpu) : Cpu :=
  { s with regs := { s.regs with rsp := s.regs.rsp + 8 }, rip := s.mem.readSize .q s.regs.rsp }

private def returnSites (base : Word) (s : Cpu) (bad : Bool) : List TraceEvent :=
  [pureAt base (if bad then 91 else 88), readAt base (if bad then 96 else 90) s.regs.rsp]

private def returning (base : Word) (s : Cpu) (bad : Bool) : Cpu :=
  returned (if bad then put base 96 s .rax invalidArgument else atPC base 90 (cleared s .rax))

private theorem returningState (base : Word) (s t : Cpu) (bad : Bool) (frame : RFrame s t)
    (live : t.ms = none) (ret : t.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp)
    (status : (transition (before s) (sent s) (ackedSize s)).status = if bad then invalidArgument else 0) :
    NormalReturn s (returning base t bad) := by
  have nret : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by rw [frame.2.1, ret]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases bad <;> exact nret
  · cases bad <;> exact congrArg (· + 8) frame.2.1
  · cases bad <;> exact status.symm
  · intro r hax hcx hdx hsi h8 h9 hsp
    have h := frame.2.2 r hax hcx hdx hsi h8 h9
    cases bad <;> cases r <;> first | contradiction | exact h
  · cases bad <;> exact live
  · cases bad <;> exact frame.1

private theorem execReturn (base : Word) (s : Cpu) (bad : Bool)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base (if bad then 91 else 88))
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Fetched base s (returnSites base s bad) (returning base s bad) := by
  cases bad
  · let t := atPC base 90 (cleared s .rax)
    have h1 : Fetched base s [pureAt base 88] t := by
      apply replayOne base s t 88 image live pc (by decide +kernel)
      · simp [show ins 88 = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ from rfl, observe, pureAt, pc]
      · change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
        rw [clearReg s .rax 2 live]
        exact advanceAt base 88 2 (cleared s .rax) pc
    have h2 : Fetched base t [readAt base 90 s.regs.rsp] (returned t) := by
      apply replayOne base t _ 90 image live rfl (by decide +kernel)
      · rfl
      · exact retStep t live target
    exact fetchedJoin h1 h2
  · let t := put base 96 s .rax invalidArgument
    have h1 : Fetched base s [pureAt base 91] t := by
      apply replayOne base s t 91 image live pc (by decide +kernel)
      · simp [show ins 91 = ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ from rfl, observe, pureAt, pc]
      · change step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = _
        rw [movSmall s .rax 2 5 live (by decide)]
        exact advancePut base 91 5 s .rax invalidArgument pc
    have h2 : Fetched base t [readAt base 96 s.regs.rsp] (returned t) := by
      apply replayOne base t _ 96 image live rfl (by decide +kernel)
      · rfl
      · exact retStep t live target
    exact fetchedJoin h1 h2

private theorem multipliedWords (v : Word) :
    Value.mulPair .q v 1200 = (BitVec.ofNat 64 (datagramSize * v.toNat),
      BitVec.ofNat 64 (datagramSize * v.toNat / limit)) := by
  have masked (x : Word) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  have uval (x : Word) : Value.uval .q x = x.toNat := masked x
  simp only [Value.mulPair, uval, Size.bits, show (1200 : Word).toNat = 1200 from rfl]
  change (BitVec.ofNat 64 ((v.toNat * 1200) % limit), BitVec.ofNat 64 ((v.toNat * 1200) / limit)) = _
  rw [Nat.mul_comm v.toNat 1200]
  change (BitVec.ofNat 64 ((1200 * v.toNat) % (2 ^ 64)),
    BitVec.ofNat 64 ((1200 * v.toNat) / (2 ^ 64))) =
    (BitVec.ofNat 64 (1200 * v.toNat), BitVec.ofNat 64 ((1200 * v.toNat) / (2 ^ 64)))
  apply congrArg (fun lo => (lo, _))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem mulCarry (v : Word) :
    Value.mulOverflow .q v 1200 = decide (limit ≤ datagramSize * v.toNat) := by
  rw [Value.mulOverflow, multipliedWords]
  apply Bool.eq_iff_iff.mpr
  have highBound : datagramSize * v.toNat / limit < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    unfold datagramSize limit
    have h := v.isLt
    omega
  simp only [bne_iff_ne, decide_eq_true_eq]
  have nonzero : BitVec.ofNat 64 (datagramSize * v.toNat / limit) ≠ 0 ↔
      datagramSize * v.toNat / limit ≠ 0 := by
    have h0 : (BitVec.ofNat 64 (datagramSize * v.toNat / limit)).toNat =
        datagramSize * v.toNat / limit := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt highBound]
    constructor
    · intro hn hz
      apply hn
      rw [hz]
      rfl
    · intro hn hz
      apply hn
      rw [← h0, hz]
      rfl
  rw [nonzero]
  unfold datagramSize limit
  omega

private def multiplied (s : Cpu) : Cpu :=
  let p := Value.mulPair .q s.regs.rax s.regs.rsi
  let over := Value.mulOverflow .q s.regs.rax s.regs.rsi
  let (sf, s) := s.undefBit
  let (zf, s) := s.undefBit
  let (af, s) := s.undefBit
  let (pf, s) := s.undefBit
  writeReg (writeReg (putFlags s (Flags.mulFlags over sf zf af pf s.flags)) .rax p.1) .rdx p.2

private theorem mulStep (s : Cpu) (live : s.ms = none) :
    step ⟨.muldiv .mul .q (.reg .rsi), 3⟩ s = advance 3 (multiplied s) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setFlags,
    Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, allOnes,
    multiplied, writeReg, putFlags, advance, Regs.get]

private def prep (base : Word) (s : Cpu) : Cpu :=
  let a := atPC base 24 (tested s .q .r8)
  if s.regs.r8 = 0 then atPC base 91 a
  else
    let b := atPC base 26 a
    let c := put base 31 b .rsi 1200
    let d := atPC base 34 (multiplied c)
    if limit ≤ datagramSize * s.regs.rax.toNat then atPC base 91 d
    else atPC base 43 (cleared (put base 41 (atPC base 36 d) .rcx 64) .rsi)

private def prepSites (s : Cpu) : List Nat :=
  [21, 24] ++ (if s.regs.r8 = 0 then []
    else [26, 31, 34] ++ (if limit ≤ datagramSize * s.regs.rax.toNat then [] else [36, 41]))

private theorem testWindow (s : Cpu) : Cc.e.eval (tested s .q .r8).flags = decide (s.regs.r8 = 0) := by
  change (tested s .q .r8).flags.zf = _
  rw [testedZF]
  simp [readReg, Regs.get, Value.trunc, Size.mask, allOnes]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem execPrep (base : Word) (s : Cpu)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 21)
    (can : canonical (relativeAddress base 91) = true) :
    Fetched base s ((prepSites s).map (pureAt base)) (prep base s) := by
  let a := atPC base 24 (tested s .q .r8)
  have h1 : Fetched base s [pureAt base 21] a := by
    apply replayOne base s a 21 image live pc (by decide +kernel)
    · simp [show ins 21 = ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ from rfl, observe, pureAt, pc]
    · change step ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ s = _
      rw [testReg s .q .r8 3 live]
      exact advanceAt base 21 3 (tested s .q .r8) pc
  have h2 : Fetched base a [pureAt base 24]
      (atPC base (if s.regs.r8 = 0 then 91 else 26) a) := by
    apply replayOne base a _ 24 image live rfl (by decide +kernel)
    · rfl
    · change step ⟨.jcc .e 65, 2⟩ a = _
      rw [branchAt base a .e 24 2 91 65 live rfl (by decide) can,
        show Cc.e.eval a.flags = _ from testWindow s]
      simp only [decide_eq_true_eq]
  by_cases zero : s.regs.r8 = 0
  · simpa only [prep, prepSites, if_pos zero, List.append_nil] using
        (fetchedJoin h1 (by simpa only [if_pos zero] using h2))
  · let b := atPC base 26 a
    let c := put base 31 b .rsi 1200
    let d := atPC base 34 (multiplied c)
    have first : Fetched base s ([21, 24].map (pureAt base)) b :=
      fetchedJoin h1 (by simpa only [if_neg zero] using h2)
    have h3 : Fetched base b [pureAt base 26] c := by
      apply replayOne base b c 26 image live rfl (by decide +kernel)
      · rfl
      · change step ⟨.mov .d (.reg .rsi) (.imm 1200), 5⟩ b = _
        rw [movSmall b .rsi 1200 5 live (by decide)]
        exact advancePut base 26 5 b .rsi 1200 rfl
    have h4 : Fetched base c [pureAt base 31] d := by
      apply replayOne base c d 31 image live rfl (by decide +kernel)
      · rfl
      · change step ⟨.muldiv .mul .q (.reg .rsi), 3⟩ c = _
        rw [mulStep c live]
        exact advanceAt base 31 3 (multiplied c) rfl
    have h5 : Fetched base d [pureAt base 34]
        (atPC base (if limit ≤ datagramSize * s.regs.rax.toNat then 91 else 36) d) := by
      apply replayOne base d _ 34 image live rfl (by decide +kernel)
      · rfl
      · change step ⟨.jcc .b 55, 2⟩ d = _
        rw [branchAt base d .b 34 2 91 55 live rfl (by decide) can]
        change atPC base (if Value.mulOverflow .q s.regs.rax 1200 then 91 else 36) d = _
        simp only [mulCarry, decide_eq_true_eq]
    by_cases over : limit ≤ datagramSize * s.regs.rax.toNat
    · have h := fetchedJoin first (fetchedJoin h3 (fetchedJoin h4 h5))
      simpa only [prep, prepSites, if_neg zero, if_pos over, List.append_nil, List.map_append]
        using h
    · let f := atPC base 36 d
      let g := put base 41 f .rcx 64
      let i := atPC base 43 (cleared g .rsi)
      have next : Fetched base d [pureAt base 34] f := by simpa only [if_neg over] using h5
      have h6 : Fetched base f [pureAt base 36] g := by
        apply replayOne base f g 36 image live rfl (by decide +kernel)
        · rfl
        · change step ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩ f = _
          rw [movSmall f .rcx 64 5 live (by decide)]
          exact advancePut base 36 5 f .rcx 64 rfl
      have h7 : Fetched base g [pureAt base 41] i := by
        apply replayOne base g i 41 image live rfl (by decide +kernel)
        · rfl
        · change step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ g = _
          rw [clearReg g .rsi 2 live]
          exact advanceAt base 41 2 (cleared g .rsi) rfl
      have h := fetchedJoin first (fetchedJoin h3 (fetchedJoin h4
        (fetchedJoin next (fetchedJoin h6 h7))))
      simpa only [prep, prepSites, if_neg zero, if_neg over, List.map_append] using h

private theorem prepFrame (base : Word) (s : Cpu) : LoopFrame s (prep base s) := by
  by_cases z : s.regs.r8 = 0
  · simp only [prep, if_pos z]
    refine ⟨⟨?_, rfl, fun _ _ _ _ _ _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩
    simp only [ambientAt, ambientTested]
  · by_cases over : limit ≤ datagramSize * s.regs.rax.toNat
    all_goals
      simp only [prep, if_neg z, over, if_true, if_false]
      refine ⟨⟨?_, rfl, ?_⟩, rfl, rfl, rfl, rfl⟩
    all_goals try
      solve | simp [ambient, multiplied, cleared, tested, atPC, put, putFlags, writeReg,
        Flags.mulFlags, Flags.logic, Flags.fromResult, Cpu.undefBit, Oracle.draw]
    all_goals
      intro r hax hcx hdx hsi h8 h9
      cases r <;> first | contradiction | rfl

private theorem prepReady (base : Word) (s : Cpu) (nonzero : s.regs.r8 ≠ 0)
    (fits : ¬ limit ≤ datagramSize * s.regs.rax.toNat) :
    let t := prep base s
    t.rip = relativeAddress base 43 ∧ t.regs.rcx = 64 ∧ t.regs.rsi = 0 ∧
      t.regs.rax = BitVec.ofNat 64 (datagramSize * s.regs.rax.toNat) := by
  simp only [prep, if_neg nonzero, if_neg fits]
  refine ⟨rfl, rfl, rfl, ?_⟩
  change (Value.mulPair .q s.regs.rax 1200).1 = _
  rw [multipliedWords]

private theorem prepRejected (base : Word) (s : Cpu)
    (bad : s.regs.r8 = 0 ∨ limit ≤ datagramSize * s.regs.rax.toNat) :
    (prep base s).rip = relativeAddress base 91 := by
  by_cases zero : s.regs.r8 = 0
  · simp only [prep, if_pos zero]
    rfl
  · simp only [prep, if_neg zero, if_pos (bad.resolve_left zero)]
    rfl

private theorem moveQuotient (base : Word) (s : Cpu)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 77) :
    Fetched base s [pureAt base 77] (put base 80 s .rax s.regs.rsi) := by
  apply replayOne base s _ 77 image live pc (by decide +kernel)
  · simp [show ins 77 = ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ from rfl, observe, pureAt, pc]
  · change step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s = _
    rw [movReg s .rax .rsi 3 live]
    exact advancePut base 77 3 s .rax s.regs.rsi pc

private theorem moveFrame (base : Word) (s : Cpu) :
    RFrame s (put base 80 s .rax s.regs.rsi) := by
  refine ⟨rfl, rfl, ?_⟩
  intro r hax _ _ _ _ _
  cases r <;> first | contradiction | rfl

private theorem addCarry (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.add .q a b f) = decide (limit ≤ a.toNat + b.toNat) := by
  have uval (x : Word) : Value.uval .q x = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp only [Cc.eval, Flags.add, Flags.addCF, uval, Size.bits, limit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

private def storeWindow (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (cc s + windowOffset) s.regs.rax}

private theorem storeStep (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ s = advance 3 (storeWindow s) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    advance, storeWindow, cc, windowOffset, Regs.get, Value.trunc, Size.mask, allOnes]

private abbrev overSum (s : Cpu) : Prop := limit ≤ s.regs.rax.toNat + s.regs.r8.toNat

private def commitState (base : Word) (s : Cpu) : Cpu :=
  let t := atPC base 83 (addQ s .rax s.regs.r8)
  if overSum s then atPC base 91 t else atPC base 88 (storeWindow (atPC base 85 t))

private def commitTrace (base : Word) (s : Cpu) : List TraceEvent :=
  [pureAt base 80, pureAt base 83] ++
    (if overSum s then [] else [writeAt base 85 (cc s + windowOffset)])

private theorem execCommit (base : Word) (s : Cpu)
    (image : memoryImage base s.mem = bytes) (live : s.ms = none)
    (pc : s.rip = relativeAddress base 80)
    (can : canonical (relativeAddress base 91) = true) :
    Fetched base s (commitTrace base s) (commitState base s) := by
  let t := atPC base 83 (addQ s .rax s.regs.r8)
  have h1 : Fetched base s [pureAt base 80] t := by
    apply replayOne base s t 80 image live pc (by decide +kernel)
    · simp [show ins 80 = ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ from rfl, observe, pureAt, pc]
    · change step ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ s = _
      rw [addRegisterQ s .rax .r8 3 live]
      exact advanceAt base 80 3 (addQ s .rax s.regs.r8) pc
  have h2 : Fetched base t [pureAt base 83] (atPC base (if overSum s then 91 else 85) t) := by
    apply replayOne base t _ 83 image live rfl (by decide +kernel)
    · rfl
    · change step ⟨.jcc .b 6, 2⟩ t = _
      rw [branchAt base t .b 83 2 91 6 live rfl (by decide) can]
      change atPC base (if Cc.b.eval (Flags.add .q s.regs.rax s.regs.r8 s.flags) then 91 else 85) t = _
      rw [addCarry]
      simp only [overSum, decide_eq_true_eq]
  by_cases over : overSum s
  · simpa only [commitTrace, commitState, if_pos over, List.append_nil] using
        (fetchedJoin h1 (by simpa only [if_pos over] using h2))
  · let u := atPC base 85 t
    have h3 : Fetched base u [writeAt base 85 (cc s + windowOffset)]
        (atPC base 88 (storeWindow u)) := by
      apply replayOne base u _ 85 image live rfl (by decide +kernel)
      · simp [show ins 85 = ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ from rfl,
          observe, Ea.addr, Ea.offset, writeAt, u, t, atPC, addQ, writeReg, putFlags, Regs.set,
          Regs.get, cc, windowOffset]
      · change step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ u = _
        rw [storeStep u live]
        exact advanceAt base 85 3 (storeWindow u) rfl
    have middle : Fetched base t [pureAt base 83] u := by simpa only [if_neg over] using h2
    simpa only [commitTrace, commitState, if_neg over] using fetchedJoin h1 (fetchedJoin middle h3)

private theorem commitFrame (base : Word) (s : Cpu) : RFrame s (commitState base s) := by
  by_cases over : overSum s
  all_goals
    simp only [commitState, over, if_true, if_false]
    refine ⟨?_, rfl, ?_⟩
    · simp [storeWindow, atPC, addQ, writeReg, putFlags, ambient, Flags.add, Flags.fromResult]
    · intro r ha _ _ _ _ _
      cases r <;> first | contradiction | rfl

private theorem commitLive (base : Word) (s : Cpu) : (commitState base s).ms = s.ms := by
  by_cases over : overSum s <;> simp only [commitState, over, if_true, if_false] <;> rfl

private def endTrace (base : Word) (s : Cpu) : List TraceEvent :=
  [pureAt base 80, pureAt base 83] ++
    (if updatesWindow (before s) (sent s) (ackedSize s) then
      [writeAt base 85 (cc s + windowOffset)] ++ returnSites base s false
    else returnSites base s true)

private theorem finishArithmetic (base : Word) (s t : Cpu) (e : Entry base s) (g : Word)
    (epoch : outsideRecovery (before s) (sent s))
    (arith : ¬ (avoidance (before s) ∧ ((before s).window = 0 ∨
      limit ≤ datagramSize * (ackedSize s).toNat)))
    (gain : g.toNat = (if avoidance (before s) then
      datagramSize * (ackedSize s).toNat / (before s).window.toNat else (ackedSize s).toNat))
    (pc : t.rip = relativeAddress base 80) (live : t.ms = none)
    (memory : t.mem = s.mem) (ccEq : cc t = cc s)
    (wreg : t.regs.r8 = (before s).window) (greg : t.regs.rax = g)
    (frame : RFrame s t) :
    ∃ u, Fetched base t (endTrace base s) u ∧ u.mem = referenceMemory s ∧ NormalReturn s u := by
  let q := commitState base t
  have commit := execCommit base t (memory ▸ e.image) live pc (e.canonicalCode 91 (by decide))
  have finalFrame := frame.trans (commitFrame base t)
  have finalLive : q.ms = none := (commitLive base t).trans live
  obtain ⟨status, update⟩ := afterChecks (before s) (sent s) (ackedSize s) g epoch arith gain
  by_cases fits : (before s).window.toNat + g.toNat < limit
  · have noOver : ¬ overSum t := by rw [overSum, wreg, greg, Nat.add_comm]; exact Nat.not_le_of_gt fits
    have updateTrue : updatesWindow (before s) (sent s) (ackedSize s) = true :=
      update.trans (decide_eq_true fits)
    simp only [if_pos fits] at status
    let value := (before s).window + g
    have memEnd : q.mem = s.mem.writeSize .q (cc s + windowOffset) value := by
      change (commitState base t).mem = _
      simp only [commitState, if_neg noOver]
      change t.mem.writeSize .q (cc t + windowOffset) (t.regs.rax + t.regs.r8) = _
      rw [memory, ccEq, greg, wreg, BitVec.add_comm g]
    have pcEnd : q.rip = relativeAddress base 88 := by
      change (commitState base t).rip = _
      simp only [commitState, if_neg noOver]
      rfl
    have installed : memoryImage base q.mem = bytes := by
      rw [memEnd]
      apply stableImage _ _ _ _ e.image
      intro i hi j hj eq
      apply e.separateCode j (by change j < 24; omega) i hi
      change base + BitVec.ofNat 64 i = cc s + 0#64 + BitVec.ofNat 64 j at eq
      simpa only [BitVec.add_zero] using eq.symm
    have ret : q.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [memEnd]
      apply output_preserves_return
      intro i j hi hj eq
      apply e.separateRet j (by change j < 24; omega) i hi
      change s.regs.rsp + BitVec.ofNat 64 i = cc s + 0#64 + BitVec.ofNat 64 j at eq
      simpa only [BitVec.add_zero] using eq.symm
    have canRet : canonical (q.mem.readSize .q q.regs.rsp) = true := by
      rw [finalFrame.2.1, ret]
      exact e.returnAddress
    have tail := execReturn base q false installed finalLive pcEnd canRet
    have traceEq : returnSites base q false = returnSites base s false := by
      unfold returnSites
      rw [show q.regs.rsp = s.regs.rsp from finalFrame.2.1]
    rw [traceEq] at tail
    refine ⟨returning base q false, ?_, ?_, returningState base s q false finalFrame finalLive ret
      (congrArg Result.status status)⟩
    · simpa only [commitTrace, if_neg noOver, endTrace, updateTrue, ccEq, ite_true,
        returnSites, finalFrame.2.1, List.append_assoc] using fetchedJoin commit tail
    · change q.mem = _
      rw [memEnd, referenceMemory, updateTrue, status]
      rfl
  · have over : overSum t := by rw [overSum, wreg, greg, Nat.add_comm]; exact Nat.le_of_not_gt fits
    have updateFalse : updatesWindow (before s) (sent s) (ackedSize s) = false :=
      update.trans (decide_eq_false fits)
    simp only [if_neg fits] at status
    have memEnd : q.mem = s.mem := by
      change (commitState base t).mem = _
      simp only [commitState, if_pos over]
      exact memory
    have pcEnd : q.rip = relativeAddress base 91 := by
      change (commitState base t).rip = _
      simp only [commitState, if_pos over]
      rfl
    have ret : q.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by rw [memEnd]
    have canRet : canonical (q.mem.readSize .q q.regs.rsp) = true := by
      rw [finalFrame.2.1, ret]
      exact e.returnAddress
    have tail := execReturn base q true (memEnd ▸ e.image) finalLive pcEnd canRet
    have traceEq : returnSites base q true = returnSites base s true := by
      unfold returnSites
      rw [show q.regs.rsp = s.regs.rsp from finalFrame.2.1]
    rw [traceEq] at tail
    refine ⟨returning base q true, ?_, ?_, returningState base s q true finalFrame finalLive ret
      (congrArg Result.status status)⟩
    · simpa only [commitTrace, if_pos over, endTrace, updateFalse, returnSites,
        finalFrame.2.1, List.append_nil, Bool.false_eq_true, ite_false] using fetchedJoin commit tail
    · change q.mem = _
      rw [memEnd, referenceMemory, updateFalse]
      rfl

private theorem expectedTraceBound (base : Word) (s : Cpu) : (expectedTrace base s).length ≤ 800 := by
  have divBound := divisionSites_bound [43, 46, 49, 52, 55, 58] [60, 63, 66, 69] [73, 75]
    (before s).window 64 (BitVec.ofNat 64 (datagramSize * (ackedSize s).toNat))
  change (divisionSites _ _ _ _ _ _).length ≤ 768 at divBound
  unfold expectedTrace
  dsimp only
  repeat' first
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    | omega

private theorem finishWithoutWrite (base : Word) (s t : Cpu) (e : Entry base s) (bad : Bool)
    (frame : RFrame s t) (memory : t.mem = s.mem) (live : t.ms = none)
    (pc : t.rip = relativeAddress base (if bad then 91 else 88))
    (status : (transition (before s) (sent s) (ackedSize s)).status = if bad then invalidArgument else 0)
    (update : updatesWindow (before s) (sent s) (ackedSize s) = false) :
    ∃ u, Fetched base t (returnSites base s bad) u ∧
      u.mem = referenceMemory s ∧ NormalReturn s u := by
  have canRet : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [memory, frame.2.1]
    exact e.returnAddress
  have tail := execReturn base t bad (memory ▸ e.image) live pc canRet
  have events : returnSites base t bad = returnSites base s bad := by
    unfold returnSites
    rw [frame.2.1]
  rw [events] at tail
  refine ⟨returning base t bad, tail, ?_, returningState base s t bad frame live (by rw [memory]) status⟩
  rw [referenceMemory, update]
  cases bad <;> exact memory

private theorem x86Contract : Contract := by
  intro base s e
  have bound := expectedTraceBound base s
  let boot := booted base s
  have bootPath := execBoot base s e
  by_cases epoch : outsideRecovery (before s) (sent s)
  · have bootPc : boot.rip = relativeAddress base 9 := by
      change (booted base s).rip = _
      simp only [booted, if_pos epoch]
      rfl
    let inputs := readGrowth base boot
    have load := execReadGrowth base boot e.image e.running bootPc (e.canonicalCode 80 (by decide))
    have head := fetchedJoin bootPath load
    have frame := (bootFrame base s).trans (growthFrame base boot)
    have wf : inputs.regs.r8 = (before s).window := rfl
    have gf : inputs.regs.rax = ackedSize s := rfl
    have cf : cc inputs = cc s := rfl
    by_cases avoid : avoidance (before s)
    · have ip : inputs.rip = relativeAddress base 21 := by
        change (readGrowth base boot).rip = _
        have h : avoidance (before boot) := avoid
        simp only [readGrowth, if_pos h]
        rfl
      let p := prep base inputs
      have head' := fetchedJoin head (execPrep base inputs e.image e.running ip (e.canonicalCode 91 (by decide)))
      have pf := prepFrame base inputs
      have pm : p.mem = s.mem := pf.2.1
      have pl : p.ms = none := pf.2.2.1.trans e.running
      have pFrame : RFrame s p := frame.trans pf.1
      have pct : cc p = cc s := pf.2.2.2.1.trans cf
      have pw : p.regs.r8 = (before s).window := pf.2.2.2.2.trans wf
      have reject (bad : (before s).window = 0 ∨ limit ≤ datagramSize * (ackedSize s).toNat) :
          ∃ u, Fetched base p (returnSites base s true) u ∧ u.mem = referenceMemory s ∧
            NormalReturn s u := by
        have bad' : inputs.regs.r8 = 0 ∨ limit ≤ datagramSize * inputs.regs.rax.toNat := by
          rwa [wf, gf]
        obtain ⟨ref, update⟩ := invalidPrep (before s) (sent s) (ackedSize s) epoch avoid bad
        exact finishWithoutWrite base s p e true pFrame pm pl (prepRejected base inputs bad')
          (congrArg Result.status ref) update
      by_cases zero : (before s).window = 0
      · have z' : inputs.regs.r8 = 0 := wf.trans zero
        obtain ⟨u, tail, mem, normal⟩ := reject (.inl zero)
        refine ⟨u, ?_, mem, normal, bound⟩
        simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_pos zero, prepSites,
          if_pos z', List.append_nil, List.map_cons, List.map_nil, List.append_assoc,
          readAt, pureAt, sizePtr, cc, returnSites, if_true] using fetchedJoin head' tail
      · have nz : inputs.regs.r8 ≠ 0 := fun h => zero (wf.symm.trans h)
        by_cases high : limit ≤ datagramSize * (ackedSize s).toNat
        · have h' : limit ≤ datagramSize * inputs.regs.rax.toNat := by rwa [gf]
          obtain ⟨u, tail, mem, normal⟩ := reject (.inr high)
          refine ⟨u, ?_, mem, normal, bound⟩
          simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_pos high,
            prepSites, if_neg nz, if_pos h', List.append_nil, List.map_cons, List.map_nil,
            List.append_assoc, readAt, pureAt, sizePtr, cc, returnSites, if_true]
            using fetchedJoin head' tail
        · have nh : ¬ limit ≤ datagramSize * inputs.regs.rax.toNat := by rwa [gf]
          obtain ⟨pp, count, q0, num⟩ := prepReady base inputs nz nh
          have number : p.regs.rax = BitVec.ofNat 64 (datagramSize * (ackedSize s).toNat) :=
            num.trans (congrArg (fun w : Word => BitVec.ofNat 64 (datagramSize * w.toNat)) gf)
          obtain ⟨t₀, division, tpc, quotient, fmt⟩ :=
            runDivision base p 63 (by decide) (pm ▸ e.image) pl pp count e.canonicalCode
          let t := put base 80 t₀ .rax t₀.regs.rsi
          let growth := divideWords (before s).window 64 0
            (BitVec.ofNat 64 (datagramSize * (ackedSize s).toNat))
          have gt : t.regs.rax = growth := by
            change t₀.regs.rsi = growth
            change p.regs.rsi = 0 at q0
            rw [quotient, pw, q0, number]
          have valid : ¬ (avoidance (before s) ∧ ((before s).window = 0 ∨
              limit ≤ datagramSize * (ackedSize s).toNat)) := fun h => h.2.elim zero high
          have gn : growth.toNat = (if avoidance (before s) then
              datagramSize * (ackedSize s).toNat / (before s).window.toNat else (ackedSize s).toNat) := by
            rw [if_pos avoid]
            exact machineQuotient_toNat _ _ zero (Nat.lt_of_not_ge high)
          have tm := fmt.2.1.trans pm
          have tl := fmt.2.2.1.trans pl
          have tc : cc t = cc s := fmt.2.2.2.1.trans pct
          have tw : t.regs.r8 = (before s).window := fmt.2.2.2.2.trans pw
          have mv := moveQuotient base t₀ (tm ▸ e.image) tl tpc
          have tf := pFrame.trans (fmt.1.trans (moveFrame base t₀))
          obtain ⟨u, tail, mem, normal⟩ :=
            finishArithmetic base s t e growth epoch valid gn rfl tl tm tc tw gt tf
          refine ⟨u, ?_, mem, normal, bound⟩
          simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_neg high,
            prepSites, if_neg nz, if_neg nh, pw, number, endTrace, loopHead, loopSubtract, loopBack,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            readAt, writeAt, pureAt, sizePtr, cc, returnSites, if_true] using
            fetchedJoin head' (fetchedJoin division (fetchedJoin mv tail))
    · have ip : inputs.rip = relativeAddress base 80 := by
        change (readGrowth base boot).rip = _
        have h : ¬ avoidance (before boot) := avoid
        simp only [readGrowth, if_neg h]
        rfl
      obtain ⟨u, tail, mem, normal⟩ := finishArithmetic base s inputs e (ackedSize s) epoch
        (fun h => avoid h.1) (by simp [avoid]) ip e.running rfl cf wf gf frame
      refine ⟨u, ?_, mem, normal, bound⟩
      simpa only [expectedTrace, if_pos epoch, if_neg avoid, endTrace, returnSites, if_true,
        List.append_assoc, readAt, writeAt, pureAt, cc, sizePtr] using fetchedJoin head tail
  · have bootPc : boot.rip = relativeAddress base 88 := by
      change (booted base s).rip = _
      simp only [booted, if_neg epoch]
      rfl
    obtain ⟨ref, update⟩ := noReaction (before s) (sent s) (ackedSize s) epoch
    obtain ⟨u, tail, mem, normal⟩ := finishWithoutWrite base s boot e false (bootFrame base s)
      rfl e.running bootPc (congrArg Result.status ref) update
    refine ⟨u, ?_, mem, normal, bound⟩
    simpa only [expectedTrace, if_neg epoch, readAt, pureAt, returnSites, Bool.false_eq_true, if_false]
      using fetchedJoin bootPath tail

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact x86Contract

#print axioms quic_cc_acked.equal

end Quic.CCAcked.X86_64

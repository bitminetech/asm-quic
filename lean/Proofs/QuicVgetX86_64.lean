import Requirements.QuicVgetX86_64
import Proofs.QuicVgetReference

namespace Quic.Vget.X86_64
open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- Scoped x86 instruction table transcribed from the exact linked symbol. -/
def instructions : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 63, 2⟩,
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩,
   ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩,
   ⟨.mov .d (.reg .r8) (.imm 1), 6⟩,
   ⟨.shift .shl .q (.reg .r8) .cl, 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jcc .b 40, 2⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩,
   ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jcc .ae 16, 2⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩,
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .rax}), 4⟩,
   ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-21)), 2⟩,
   ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .r9), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
   ⟨.ret, 1⟩]

theorem decode_image : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

theorem image_partition : (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [bytes.length] := by
  decide +kernel

theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem fetchedAt {base : Word} {s t u : Cpu} {trace : List TraceEvent} {i : Instr}
    (n : Nat) (image : memoryImage base s.mem = bytes) (running : s.ms = none)
    (pc : s.rip = relativeAddress base n) (decoded : decode (bytes.drop n) = some i)
    {event : TraceEvent} (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base t trace u) :
    Fetched base s (event :: trace) u := by
  rw [← seen]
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

theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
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
theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

theorem stableImage (base p value : Word) (m : Mem) (image : memoryImage base m = bytes)
    (apart : Apart base bytes.length p 8) : memoryImage base (m.writeSize .q p value) = bytes := by
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m p _ value (fun j hj => apart i bound j hj))

theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Word) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

def cleared (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  { s with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2 }

theorem clearRax (s : Cpu) (live : s.ms = none) : step instructions[21] s = cleared s := by
  simp [instructions, cleared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[22] s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [instructions, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]


private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

private theorem dwordMask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 0xffffffff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 32 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have h := byte.isLt; omega)]

private theorem byteLoad (s : Cpu) (idx : Option GPR) (n : Nat) (rd : GPR) (live : s.ms = none) :
    step ⟨.movx .zero .d .b rd (.mem {base := some .rdi, index := idx}), n⟩ s =
      {s with regs := s.regs.set rd ((s.mem.read (s.regs.rdi + (idx.map s.regs.get).getD 0)).zeroExtend 64), rip := s.rip + BitVec.ofNat 64 n} := by
  cases idx <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, byteMask, dwordMask, Scale.toVal]

private theorem atSite {base : Word} {s t u : Cpu} {trace : List TraceEvent}
    {event : TraceEvent} (i : Fin offsets.length) (image : memoryImage base s.mem = bytes)
    (running : s.ms = none) (pc : s.rip = relativeAddress base offsets[i.val])
    (seen : observe s instructions[i.val]! = event)
    (next : step instructions[i.val]! s = t) (tail : Fetched base t trace u) :
    Fetched base s (event :: trace) u := by
  have decoded : decode (bytes.drop offsets[i.val]) = some instructions[i.val]! := by
    have eq := congrArg (fun a : List (Option Instr) => a[i.val]!) decode_image
    have valid : i.val < instructions.length := i.isLt
    simpa [List.getElem!_eq_getElem?_getD, i.isLt, valid] using eq
  exact fetchedAt _ image running pc decoded seen next tail

private theorem loadCount (s : Cpu) (live : s.ms = none) :
    step instructions[0] s =
      {s with regs := {s.regs with rax := available s}, rip := s.rip + 3} := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView, available, availablePtr]

private def tested (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  {q with flags := Flags.logic .q s.regs.rax af s.flags, rip := s.rip + 3}

private theorem testRax (s : Cpu) (live : s.ms = none) :
    step instructions[1] s = tested s := by
  simp [instructions, tested, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Value.trunc, Size.mask, allOnes]

private theorem jccTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (yes : c.eval s.flags = true) (valid : canonical (s.rip + 2#64 + d) = true) :
    step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, yes, valid]

private theorem jccNotTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (no : c.eval s.flags = false) :
    step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, no]

private theorem movD (s : Cpu) (live : s.ms = none) (dst : GPR) (v : Word) (length : Nat) :
    step ⟨.mov .d (.reg dst) (.imm v), length⟩ s =
      {s with regs := s.regs.set dst (v &&& 0xffffffff#64), rip := s.rip + BitVec.ofNat 64 length} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

private theorem finishError (base : Word) (q : Cpu)
    (code : memoryImage base q.mem = bytes) (live : q.ms = none)
    (pc : q.rip = relativeAddress base 71)
    (target : canonical (q.mem.readSize .q q.regs.rsp) = true) :
    let after := {q with regs := {q.regs with rax := 2}, rip := relativeAddress base 76}
    let final := {after with regs := {after.regs with rsp := q.regs.rsp + 8}, rip := q.mem.readSize .q q.regs.rsp}
    Fetched base q [(relativeAddress base 71, none, none),
      (relativeAddress base 76, some (q.regs.rsp, 8), none)] final := by
  dsimp only
  let a := {q with regs := {q.regs with rax := 2}, rip := relativeAddress base 76}
  have mv : step instructions[23] q = a := by
    have h := movD q live .rax 2 5
    simpa [a, instructions, pc, relativeAddress, Regs.set, BitVec.add_assoc] using h
  refine atSite ⟨23, by decide⟩ code live pc ?_ mv ?_
  · simp [observe, instructions, pc]
  have rtn := ret a live target
  refine atSite ⟨24, by decide⟩ code live rfl rfl ?_ (.done _)
  exact rtn

private theorem executeEmpty (base : Word) (s : Cpu) (e : Entry base s)
    (zero : available s = 0#64) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps := by
  let a := {s with regs := {s.regs with rax := available s}, rip := s.rip + 3}
  let b := tested a
  let c := {b with rip := relativeAddress base 71}
  let d := {c with regs := {c.regs with rax := 2}, rip := relativeAddress base 76}
  let t := {d with regs := {d.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
  have br : step instructions[2] b = c := by
    have target : canonical (b.rip + 2#64 + 63#64) = true := by
      simpa [a, b, tested, Cpu.undefBit, e.pc, relativeAddress, BitVec.add_assoc] using
        e.canonicalCode 71 (by decide)
    have yes : Cc.eval .e b.flags = true := by
      simp [a, b, tested, Cpu.undefBit, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, zero]
    have h := jccTaken b e.running .e 63 yes target
    simpa [instructions, c, a, b, tested, Cpu.undefBit, e.pc, relativeAddress, BitVec.add_assoc] using h
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, path, zero, if_true, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    refine atSite ⟨0, by decide⟩ e.image e.running ?_ ?_ (loadCount s e.running) ?_
    · simp [relativeAddress, e.pc, offsets]
    · simp [observe, instructions, relativeAddress, e.pc, Ea.addr, Ea.offset,
        Regs.get, availablePtr]
    refine atSite ⟨1, by decide⟩ e.image e.running ?_ ?_ (testRax a e.running) ?_
    · simp [a, relativeAddress, e.pc, offsets]
    · simp [a, observe, instructions, relativeAddress, e.pc]
    refine atSite ⟨2, by decide⟩ e.image e.running ?_ ?_ br ?_
    · simp [b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets, BitVec.add_assoc]
    · simp [b, tested, a, Cpu.undefBit, observe, instructions, relativeAddress, e.pc, BitVec.add_assoc]
    exact finishError base c e.image e.running rfl e.returnAddress
  · simp [referenceMemory, zero, wireBytes, writeReference, reference,
      EthLib.Networking.Quic.Varint.decodeList]
    rfl
  · simp [NormalReturn, t, d, c, b, a, tested, Cpu.undefBit, ambient, Flags.logic, Flags.fromResult,
      e.running, zero, statusWord, wireBytes, reference, EthLib.Networking.Quic.Varint.decodeList]
  · simp [expectedTrace, path, zero, expectedSteps]

private def shifted (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) : Cpu :=
  let a := Value.trunc sz (s.regs.get dst)
  let res := match k with
    | .shl => Value.trunc sz (a <<< n)
    | .shr => a >>> n
    | .sar => Value.sar sz a n
  let b := if n = 0 then s else
    let (cf, s) := s.undefBit
    let (ofl, s) := s.undefBit
    let (af, s) := s.undefBit
    s.setFlags (Flags.shiftFlags k sz a res n cf ofl af s.flags)
  {b with regs := b.regs.set dst (Value.writeView sz (b.regs.get dst) res), rip := s.rip + BitVec.ofNat 64 len}

private theorem shiftStep (s : Cpu) (live : s.ms = none) (k : ShiftKind) (sz : Size) (dst : GPR)
    (amt : ShiftAmt) (len : Nat) :
    step ⟨.shift k sz (.reg dst) amt, len⟩ s =
    shifted s k sz dst (Flags.shiftCount sz (match amt with
      | .imm8 v => v
      | .cl => (s.getReg .b .rcx).setWidth 8)) len := by
  cases amt <;> simp [shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip] <;> split <;> simp_all [Cpu.undefBit, Cpu.setFlags] <;> cases k <;> simp

private theorem readShifted (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).regs =
    let a := Value.trunc sz (s.regs.get dst)
    let res := match k with
      | .shl => Value.trunc sz (a <<< n)
      | .shr => a >>> n
      | .sar => Value.sar sz a n
    s.regs.set dst (Value.writeView sz (s.regs.get dst) res) := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

private theorem shiftedRip (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).rip = s.rip + BitVec.ofNat 64 len := rfl

private theorem shiftedMemory (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).mem = s.mem := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

private theorem shiftedRunning (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).ms = s.ms := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

private theorem shiftedAmbient (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    ambient (shifted s k sz dst n len) = ambient s := by
  by_cases hz : n = 0 <;> simp [shifted, hz, ambient, Cpu.undefBit, Cpu.setFlags]
  unfold Flags.shiftFlags
  cases k <;> split <;> rfl

private theorem selectedWidth_eq (s : Cpu) (availableNotZero : available s ≠ 0#64) :
    selectedWidth s = tagWidth (s.mem.read (input s)) := by
  unfold selectedWidth width tagWidth
  exact if_neg availableNotZero

private theorem tagNat (b : BitVec 8) :
    ((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat = b.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
    Nat.shiftRight_eq_div_pow]

private theorem widthShift (b : BitVec 8) :
    (1#64 <<< (b.toNat / 64)) = BitVec.ofNat 64 (tagWidth b) := by
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem copyFirst (s : Cpu) (live : s.ms = none) (a : BitVec 8)
    (reg : s.regs.rcx = a.zeroExtend 64) :
    step instructions[4] s =
      {s with regs := {s.regs with r9 := a.zeroExtend 64}, rip := s.rip + 3} := by
  simp [instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Value.writeView, Size.mask, reg, dwordMask]

private theorem shiftFirstReg (s : Cpu) (b : BitVec 8) (rcx : s.regs.rcx = b.zeroExtend 64) :
    (shifted s .shr .d .rcx 6 3).regs =
      {s.regs with rcx := (b.zeroExtend 64 : Word) >>> (6 : Nat)} := by
  rw [readShifted]
  have mask : (((b.zeroExtend 64 : Word) >>> (6 : Nat)) &&& 0xffffffff#64) =
      ((b.zeroExtend 64 : Word) >>> (6 : Nat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, tagNat]
    change (b.toNat / 64) &&& (2^32 - 1) = b.toNat / 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  simp [Regs.get, Regs.set, rcx, Value.trunc, Value.writeView, Size.mask, dwordMask, mask]

private theorem shiftWidthReg (s : Cpu) (b : BitVec 8) (r8 : s.regs.r8 = 1#64)
    (rcx : s.regs.rcx = (b.zeroExtend 64 : Word) >>> (6 : Nat)) :
    let cnt := Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)
    (shifted s .shl .q .r8 cnt 3).regs =
      {s.regs with r8 := BitVec.ofNat 64 (tagWidth b)} := by
  dsimp only
  rw [readShifted]
  have limit := b.isLt
  have ct : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = b.toNat / 64 := by
    have rcxNat : s.regs.rcx.toNat = b.toNat / 64 := rcx ▸ tagNat b
    simp only [Flags.shiftCount, Cpu.getReg, Regs.get, Value.trunc, Size.mask,
      Bool.false_eq_true, if_false, BitVec.toNat_setWidth, BitVec.toNat_and, rcxNat]
    change (((b.toNat / 64) &&& (2^8 - 1)) % 2^8) % 64 = b.toNat / 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2^8),
      Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2^8),
      Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 64)]
  rw [ct]
  simp [Value.writeView, Value.trunc, Size.mask, allOnes, Regs.get, Regs.set, r8, widthShift]

private def prefixTrace (base input count : Word) : List TraceEvent :=
  [(base, some (count, 8), none), (relativeAddress base 3, none, none),
   (relativeAddress base 6, none, none), (relativeAddress base 8, some (input, 1), none),
   (relativeAddress base 11, none, none), (relativeAddress base 14, none, none),
   (relativeAddress base 17, none, none), (relativeAddress base 23, none, none)]

private structure PrefixResult (base : Word) (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = relativeAddress base 26
  memory : t.mem = s.mem
  width : t.regs.r8 = BitVec.ofNat 64 (tagWidth (s.mem.read (input s)))
  count : t.regs.rax = available s
  first : t.regs.r9 = (s.mem.read (input s)).zeroExtend 64
  regs : t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8, r9 := t.regs.r9}
  ambient : ambient t = ambient s

private theorem runPrefix (base : Word) (s : Cpu) (e : Entry base s) (nonzero : available s ≠ 0#64) :
    ∃ q, PrefixResult base s q ∧ ∀ {t trace}, Fetched base q trace t →
      Fetched base s (prefixTrace base (input s) (availablePtr s) ++ trace) t := by
  let a := {s with regs := {s.regs with rax := available s}, rip := s.rip + 3}
  let b := tested a
  let c := {b with rip := b.rip + 2#64}
  let byte := s.mem.read (input s)
  let x := byte.zeroExtend 64
  let d := {c with regs := {c.regs with rcx := x}, rip := c.rip + 3}
  let f := {d with regs := {d.regs with r9 := x}, rip := d.rip + 3}
  let g := shifted f .shr .d .rcx 6 3
  let h := {g with regs := {g.regs with r8 := 1}, rip := g.rip + 6}
  let q := shifted h .shl .q .r8 (Flags.shiftCount .q ((h.getReg .b .rcx).setWidth 8)) 3
  have no : Cc.eval .e b.flags = false := by
    simp [a, b, tested, Cpu.undefBit, Cc.eval, Flags.logic, Flags.fromResult,
      Value.isZero, Value.uval, Size.mask, allOnes, nonzero]
  have step2 : step instructions[2] b = c := jccNotTaken b e.running .e 63 no
  have step3 : step instructions[3] c = d := by
    simpa [d, c, a, b, tested, Cpu.undefBit, instructions, Regs.set, byte, x, input]
      using byteLoad c none 3 .rcx e.running
  have step4 : step instructions[4] d = f := copyFirst d e.running byte rfl
  have step5 : step instructions[5] f = g := shiftStep f e.running .shr .d .rcx (.imm8 6) 3
  have gLive : g.ms = none := (shiftedRunning f .shr .d .rcx 6 3).trans e.running
  have step6 : step instructions[6] g = h := by
    simpa [h, instructions, Regs.set] using movD g gLive .r8 1 6
  have step7 : step instructions[7] h = q := shiftStep h gLive .shl .q .r8 .cl 3
  have gRegs : g.regs = {f.regs with rcx := x >>> (6 : Nat)} := shiftFirstReg f byte rfl
  have qr : q.regs = {h.regs with r8 := BitVec.ofNat 64 (tagWidth byte)} :=
    shiftWidthReg h byte rfl (show g.regs.rcx = x >>> (6 : Nat) by rw [gRegs])
  have gImage : memoryImage base g.mem = bytes := by
    rw [shiftedMemory]
    exact e.image
  refine ⟨q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (shiftedRunning h .shl .q .r8 _ 3).trans gLive
  · simp [q, h, g, shiftedRip, f, d, c, b, a, tested, Cpu.undefBit, e.pc, relativeAddress,
      BitVec.add_assoc]
  · rw [shiftedMemory]
    change g.mem = s.mem
    rw [shiftedMemory]
    rfl
  · rw [qr]
  · rw [qr]
    change g.regs.rax = _
    rw [gRegs]
    try rfl
  · rw [qr]
    change g.regs.r9 = _
    rw [gRegs]
    try rfl
  · rw [qr, show h.regs = {g.regs with r8 := 1} from rfl, gRegs]
    rfl
  · rw [shiftedAmbient]
    change ambient g = ambient s
    rw [shiftedAmbient]
    simp [f, d, c, b, a, tested, Cpu.undefBit, ambient, Flags.logic, Flags.fromResult]
  · intro t trace suffix
    unfold prefixTrace
    simp only [List.cons_append, List.nil_append]
    refine atSite ⟨0, by decide⟩ e.image e.running ?_ ?_ (loadCount s e.running) ?_
    · simp [relativeAddress, e.pc, offsets]
    · simp [observe, instructions, relativeAddress, e.pc, Ea.addr, Ea.offset,
        Regs.get, availablePtr]
    refine atSite ⟨1, by decide⟩ e.image e.running ?_ ?_ (testRax a e.running) ?_
    · simp [a, relativeAddress, e.pc, offsets]
    · simp [a, observe, instructions, relativeAddress, e.pc]
    refine atSite ⟨2, by decide⟩ e.image e.running ?_ ?_ step2 ?_
    · simp [b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets, BitVec.add_assoc]
    · simp [b, tested, a, Cpu.undefBit, observe, instructions, relativeAddress, e.pc, BitVec.add_assoc]
    refine atSite ⟨3, by decide⟩ e.image e.running ?_ ?_ step3 ?_
    · simp [c, b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets, BitVec.add_assoc]
    · simp [c, b, tested, a, Cpu.undefBit, observe, instructions, relativeAddress, e.pc,
        Ea.addr, Ea.offset, Regs.get, input, BitVec.add_assoc]
    refine atSite ⟨4, by decide⟩ e.image e.running ?_ ?_ step4 ?_
    · simp [d, c, b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets, BitVec.add_assoc]
    · simp [d, c, b, tested, a, Cpu.undefBit, observe, instructions, relativeAddress, e.pc,
        BitVec.add_assoc]
    refine atSite ⟨5, by decide⟩ e.image e.running ?_ ?_ step5 ?_
    · simp [f, d, c, b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets, BitVec.add_assoc]
    · simp [f, d, c, b, tested, a, Cpu.undefBit, observe, instructions, relativeAddress, e.pc,
        BitVec.add_assoc]
    refine atSite ⟨6, by decide⟩ gImage gLive ?_ ?_ step6 ?_
    · simp [g, shiftedRip, f, d, c, b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets,
        BitVec.add_assoc]
    · simp [g, shiftedRip, f, d, c, b, tested, a, Cpu.undefBit, observe, instructions,
        relativeAddress, e.pc, BitVec.add_assoc]
    refine atSite ⟨7, by decide⟩ gImage gLive ?_ ?_ step7 suffix
    · simp [h, g, shiftedRip, f, d, c, b, tested, a, Cpu.undefBit, relativeAddress, e.pc, offsets,
        BitVec.add_assoc]
    · simp [h, g, shiftedRip, f, d, c, b, tested, a, Cpu.undefBit, observe, instructions,
        relativeAddress, e.pc, BitVec.add_assoc]

private def compared (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r8 s.flags, rip := s.rip + 3}

private theorem cmpStep (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s = compared s := by
  simp [compared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Size.mask, allOnes]

private theorem widthLimited (b : BitVec 8) : tagWidth b ≤ 8 := by
  have := b.isLt
  have n : b.toNat / 64 = 0 ∨ b.toNat / 64 = 1 ∨ b.toNat / 64 = 2 ∨ b.toNat / 64 = 3 := by omega
  rcases n with h | h | h | h <;> simp [tagWidth, h]

private def afterCapacity (base : Word) (q : Cpu) (fits : Prop) [Decidable fits] : Cpu :=
  {compared q with rip := relativeAddress base (if fits then 31 else 71)}

private theorem capacityPrefix (base : Word) (s q : Cpu) (e : Entry base s)
    (nonzero : available s ≠ 0#64) (p : PrefixResult base s q) :
    let r := afterCapacity base q (selectedWidth s ≤ (available s).toNat)
    ∀ {t trace}, Fetched base r trace t → Fetched base q
      ((relativeAddress base 26, none, none) :: (relativeAddress base 29, none, none) :: trace) t := by
  dsimp only
  intro t trace suffix
  have wNat : q.regs.r8.toNat = selectedWidth s := by
    rw [p.width, selectedWidth_eq s nonzero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (widthLimited _) (by decide)
  have cf : Cc.eval .b (compared q).flags = decide ((available s).toNat < selectedWidth s) := by
    simp [compared, Cc.eval, carry, wNat, p.count]
  have img : memoryImage base q.mem = bytes := p.memory ▸ e.image
  refine atSite ⟨8, by decide⟩ img p.live p.pc ?_ (cmpStep q p.live) ?_
  · simp [observe, instructions, p.pc]
  have cpc : (compared q).rip = relativeAddress base 29 := by
    simp [compared, p.pc, relativeAddress, BitVec.add_assoc]
  refine atSite ⟨9, by decide⟩ img p.live cpc ?_ ?_ suffix
  · simp [observe, instructions, cpc]
  by_cases fits : selectedWidth s ≤ (available s).toNat
  · have no : Cc.eval .b (compared q).flags = false := by simp [cf, Nat.not_lt_of_ge fits]
    simpa [afterCapacity, fits, instructions, cpc, relativeAddress, BitVec.add_assoc] using
      jccNotTaken (compared q) p.live .b 40 no
  · have yes : Cc.eval .b (compared q).flags = true := by simp [cf, Nat.lt_of_not_ge fits]
    have valid : canonical ((compared q).rip + 2#64 + 40#64) = true := by
      simpa [cpc, relativeAddress, BitVec.add_assoc] using e.canonicalCode 71 (by decide)
    simpa [afterCapacity, fits, instructions, cpc, relativeAddress, BitVec.add_assoc] using
      jccTaken (compared q) p.live .b 40 yes valid

private theorem executeShort (base : Word) (s : Cpu) (e : Entry base s)
    (nonzero : available s ≠ 0#64) (short : (available s).toNat < selectedWidth s) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps := by
  obtain ⟨q, p, pre⟩ := runPrefix base s e nonzero
  let r := afterCapacity base q (selectedWidth s ≤ (available s).toNat)
  let a := {r with regs := {r.regs with rax := 2}, rip := relativeAddress base 76}
  let t := {a with regs := {a.regs with rsp := q.regs.rsp + 8}, rip := q.mem.readSize .q q.regs.rsp}
  have nofit := Nat.not_le_of_lt short
  have qrsp : q.regs.rsp = s.regs.rsp := by rw [p.regs]
  have decoded := reference_cases (available s) s.mem.read (input s) s.mem
    (fun w v => (s.mem.writeSize .q (output s) w).writeSize .q (relativeAddress (output s) 8) v)
  change (statusWord (available s) s.mem.read (input s) =
    if available s ≠ 0#64 ∧ selectedWidth s ≤ (available s).toNat then 0 else 2) ∧
      referenceMemory s = _ at decoded
  simp only [← show selectedWidth s = width (available s) s.mem.read (input s) from rfl,
    nonzero, nofit, and_false, if_false] at decoded
  have shape : expectedTrace base s = prefixTrace base (input s) (availablePtr s) ++
      [(relativeAddress base 26, none, none), (relativeAddress base 29, none, none),
       (relativeAddress base 71, none, none), (relativeAddress base 76, some (s.regs.rsp, 8), none)] := by
    simp [expectedTrace, path, nonzero, nofit, prefixTrace, relativeAddress]
  refine ⟨t, ?_, ?_, ?_, by simp [shape, prefixTrace, expectedSteps]⟩
  · rw [shape]
    apply pre
    apply capacityPrefix base s q e nonzero p
    have img : memoryImage base r.mem = bytes := p.memory ▸ e.image
    have rPC : r.rip = relativeAddress base 71 := by simp [r, afterCapacity, nofit]
    have retAddr : canonical (r.mem.readSize .q r.regs.rsp) = true := by
      change canonical (q.mem.readSize .q q.regs.rsp) = true
      rw [p.memory, qrsp]
      exact e.returnAddress
    have trace := finishError base r img p.live rPC retAddr
    change Fetched base r [(relativeAddress base 71, none, none),
      (relativeAddress base 76, some (q.regs.rsp, 8), none)] t at trace
    rwa [qrsp] at trace
  · exact p.memory.trans decoded.2.symm
  · refine ⟨?_, p.live, ?_, ?_⟩
    · change q.mem.readSize .q q.regs.rsp = s.mem.readSize .q s.regs.rsp
      rw [p.memory, qrsp]
    · exact (show ambient t = ambient q from rfl).trans p.ambient
    · change {q.regs with rax := 2, rsp := q.regs.rsp + 8} = _
      rw [decoded.1, p.regs]
      rfl

#print axioms executeEmpty
#print axioms executeShort
#print axioms decode_image
#print axioms image_partition
end Quic.Vget.X86_64

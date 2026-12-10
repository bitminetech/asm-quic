import Requirements.QuicRd16X86_64

namespace Quic.Rd16.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 2048
set_option pp.maxSteps 180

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

theorem clearRax (s : Cpu) (live : s.ms = none) : step clearStatus s = cleared s := by
  simp [clearStatus, cleared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step returnInstruction s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [returnInstruction, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]


private theorem cmpAvailable (s : Cpu) (live : s.ms = none) :
    step checkAvailable s =
      {s with flags := Flags.sub .q (available s) 2 s.flags, rip := s.rip + 4} := by
  simp [checkAvailable, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allOnes, available, availablePtr]

private theorem branchShort (s : Cpu) (n : Word) (f : Flags) (live : s.ms = none)
    (flags : s.flags = Flags.sub .q n 2 f) (target : canonical (s.rip + 2 + 18) = true) :
    step skipShort s =
      {s with rip := if sufficient n then s.rip + 2 else s.rip + 2 + 18} := by
  change canonical (s.rip + 2#64 + 18#64) = true at target
  by_cases h : sufficient n <;>
    simp [skipShort, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target,
      Cc.eval, flags, carry, h, Nat.lt_of_not_ge, Nat.not_lt_of_ge, Cpu.setRip]

private theorem shortCode (s : Cpu) (live : s.ms = none) :
    step shortStatus s = {s with regs := {s.regs with rax := 2}, rip := s.rip + 5} := by
  simp [shortStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.trunc,
    Value.writeView, Size.mask]

private theorem storeWord (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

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

private theorem byteLoad (s : Cpu) (offset : Int) (n : Nat) (rd : GPR) (live : s.ms = none) :
    step ⟨.movx .zero .d .b rd (.mem {base := some .rdi, disp := offset}), n⟩ s =
      {s with regs := s.regs.set rd ((s.mem.read (s.regs.rdi + (↑offset : Word))).zeroExtend 64), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, byteMask, dwordMask]

private def shifted (s : Cpu) (rd : GPR) (count : Nat) : Cpu :=
  let data := s.regs.get rd &&& 0xffffffff#64
  let value := (data <<< count) &&& 0xffffffff#64
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with regs := s.regs.set rd value, rip := s.rip + 3, flags := Flags.shiftFlags .shl .d data value count cf ofl af s.flags}

private theorem shift8 (s : Cpu) (live : s.ms = none) : step shiftFirst s = shifted s .rax 8 := by
  simp [shiftFirst, shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, BitVec.and_assoc]

private theorem shift8_df (a b : Word) (cf ofl af : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .d a b 8 cf ofl af f).df = f.df := rfl

private def combined (s : Cpu) : Cpu :=
  let value := ((s.regs.rax &&& 0xffffffff#64) ||| (s.regs.rcx &&& 0xffffffff#64)) &&& 0xffffffff#64
  let (af, s) := s.undefBit
  {s with regs := {s.regs with rax := value}, flags := Flags.logic .d value af s.flags, rip := s.rip + 2}

private theorem combine (s : Cpu) (live : s.ms = none) : step combineFirst s = combined s := by
  simp [combineFirst, combined, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    BitVec.and_assoc]

private theorem combine_append (a b : BitVec 8) :
    ((((a.zeroExtend 64 &&& 0xffffffff#64) <<< 8) &&& 0xffffffff#64 &&& 0xffffffff#64) |||
      (b.zeroExtend 64 &&& 0xffffffff#64)) &&& 0xffffffff#64 =
    (a ++ b).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  intro hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b : BitVec 8) : (a ++ b).zeroExtend 64 =
    BitVec.ofNat 64 (256 * a.toNat + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), BitVec.toNat_ofNat]
  change (a ++ b).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  omega


private theorem reference_value (a b : BitVec 8) :
    EthLib.Base.ByteOrder.ofBE [UInt8.ofBitVec a, UInt8.ofBitVec b] = 256 * a.toNat + b.toNat := by
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]

private theorem value_eq (a b : BitVec 8) :
    let mask : Word := 0xffffffff
    let x := ((a.zeroExtend 64 &&& mask) <<< 8) &&& mask
    ((x &&& mask) ||| (b.zeroExtend 64 &&& mask)) &&& mask =
      BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE [UInt8.ofBitVec a, UInt8.ofBitVec b]) := by
  rw [reference_value, ← append_value a b]
  exact combine_append a b

private theorem replay (base : Word) (s : Cpu) (e : Entry base s) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ 9 := by
  let s1 : Cpu := {s with flags := Flags.sub .q (available s) 2 s.flags, rip := s.rip + 4}
  have h0 := cmpAvailable s e.running
  have target : canonical (s1.rip + 2 + 18) = true := by
    simpa [s1, e.pc, relativeAddress, BitVec.add_assoc] using e.canonicalCode 24 (by decide)
  have branch := branchShort s1 (available s) s.flags e.running rfl target
  by_cases enough : sufficient (available s)
  · let s2 : Cpu := {s1 with rip := s1.rip + 2}
    let a := s.mem.read (input s)
    let b := s.mem.read (input s + 1)
    let s3 : Cpu := {s2 with regs := {s2.regs with rax := a.zeroExtend 64}, rip := s2.rip + 3}
    let s4 := shifted s3 .rax 8
    let s5 : Cpu := {s4 with regs := {s4.regs with rcx := b.zeroExtend 64}, rip := s4.rip + 4}
    let s6 := combined s5
    let s7 : Cpu := {s6 with mem := s.mem.writeSize .q (output s) s6.regs.rax, rip := s6.rip + 3}
    let s8 := cleared s7
    let result : Cpu := {s8 with regs := {s8.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
    have h1 : step skipShort s1 = s2 := by simpa [enough, s2] using branch
    have h2 : step loadFirst s2 = s3 := by
      simpa [loadFirst, s2, s1, s3, Regs.set, input, a, show ((0 : Int) : Word) = 0#64 from rfl] using byteLoad s2 0 3 .rax e.running
    have h3 : step shiftFirst s3 = s4 := shift8 s3 e.running
    have h4 : step loadSecond s4 = s5 := by
      simpa [loadSecond, s5, s4, s3, s2, s1, shifted, Cpu.undefBit, Regs.set, input, b]
        using byteLoad s4 1 4 .rcx e.running
    have h5 : step combineFirst s5 = s6 := combine s5 e.running
    have h6 : step storeOutput s6 = s7 := storeWord s6 e.running
    have h7 : step clearStatus s7 = s8 := clearRax s7 e.running
    have preservedRet := output_preserves_return s.mem (output s) s.regs.rsp s6.regs.rax
      (fun i j hi hj eq => e.separateRet j hj i hi eq.symm)
    have h8 : step returnInstruction s8 = result := by
      have stk : s8.mem.readSize .q s8.regs.rsp = s.mem.readSize .q s.regs.rsp := preservedRet
      rw [ret s8 e.running (by rw [stk]; exact e.returnAddress), stk]
      rfl
    have imageOut := stableImage base (output s) s6.regs.rax s.mem e.image
      (fun i hi j hj eq => e.separateCode j hj i hi eq.symm)
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_true, List.cons_append, List.nil_append]
      refine fetchedAt (s := s) (i := checkAvailable) 0 e.image e.running ?_ (by decide +kernel) ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set]
      · simp [observe, checkAvailable, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set]
      refine fetchedAt (s := s1) (i := skipShort) 4 e.image (show s1.ms = none from e.running) ?_ (by decide +kernel) ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s1]
      · simp [observe, skipShort, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s1]
      refine fetchedAt (s := s2) (i := loadFirst) 6 e.image (show s2.ms = none from e.running) ?_ (by decide +kernel) ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s2, s1]
      · simp [observe, loadFirst, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s2, s1]
      refine fetchedAt (s := s3) (i := shiftFirst) 9 e.image (show s3.ms = none from e.running) ?_ (by decide +kernel) ?_ h3 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s3, s2, s1]
      · simp [observe, shiftFirst, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s3, s2, s1]
      refine fetchedAt (s := s4) (i := loadSecond) 12 e.image (show s4.ms = none from e.running) ?_ (by decide +kernel) ?_ h4 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s4, s3, s2, s1]
      · simp [observe, loadSecond, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s4, s3, s2, s1]
      refine fetchedAt (s := s5) (i := combineFirst) 16 e.image (show s5.ms = none from e.running) ?_ (by decide +kernel) ?_ h5 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s5, s4, s3, s2, s1]
      · simp [observe, combineFirst, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s5, s4, s3, s2, s1]
      refine fetchedAt (s := s6) (i := storeOutput) 18 e.image (show s6.ms = none from e.running) ?_ (by decide +kernel) ?_ h6 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s6, s5, s4, s3, s2, s1]
      · simp [observe, storeOutput, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s6, s5, s4, s3, s2, s1]
      refine fetchedAt (s := s7) (i := clearStatus) 21 imageOut (show s7.ms = none from e.running) ?_ (by decide +kernel) ?_ h7 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s7, s6, s5, s4, s3, s2, s1]
      · simp [observe, clearStatus, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s7, s6, s5, s4, s3, s2, s1]
      refine fetchedAt (s := s8) (i := returnInstruction) 23 imageOut (show s8.ms = none from e.running) ?_ (by decide +kernel) ?_ h8 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s8, s7, s6, s5, s4, s3, s2, s1]
      · simp [observe, returnInstruction, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s8, s7, s6, s5, s4, s3, s2, s1]
      exact .done _
    · have value := value_eq a b
      simp [s6, s5, s4, s3, shifted, combined, Cpu.undefBit, Regs.get, Regs.set] at value ⊢
      simpa [result, s8, s7, cleared, Cpu.undefBit, referenceMemory, writeReference, decodeField,
        reference, enough, a, b, s6, s5, s4, s3, shifted, combined, Regs.get, Regs.set]
        using congrArg (s.mem.writeSize .q (output s)) value
    · simp [NormalReturn, ambient, statusWord, reference, status, enough, e.running, result, s8, s7,
        s6, s5, s4, s3, s2, s1, cleared, shifted, combined, Cpu.undefBit, Regs.get, Regs.set,
        Flags.logic, Flags.fromResult, shift8_df, Flags.sub]
  · let s2 : Cpu := {s1 with rip := s1.rip + 2 + 18}
    let s3 : Cpu := {s2 with regs := {s2.regs with rax := 2}, rip := s2.rip + 5}
    let result : Cpu := {s3 with regs := {s3.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
    have h1 : step skipShort s1 = s2 := by simpa [enough, s2] using branch
    have h2 : step shortStatus s2 = s3 := shortCode s2 e.running
    have h3 : step returnInstruction s3 = result := ret s3 e.running e.returnAddress
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_false, List.cons_append, List.nil_append]
      refine fetchedAt (s := s) (i := checkAvailable) 0 e.image e.running ?_ (by decide +kernel) ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set]
      · simp [observe, checkAvailable, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set]
      refine fetchedAt (s := s1) (i := skipShort) 4 e.image (show s1.ms = none from e.running) ?_ (by decide +kernel) ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s1]
      · simp [observe, skipShort, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s1]
      refine fetchedAt (s := s2) (i := shortStatus) 24 e.image (show s2.ms = none from e.running) ?_ (by decide +kernel) ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s2, s1]
      · simp [observe, shortStatus, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s2, s1]
      refine fetchedAt (s := s3) (i := returnInstruction) 29 e.image (show s3.ms = none from e.running) ?_ (by decide +kernel) ?_ h3 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, shifted, combined, cleared, Regs.set, s3, s2, s1]
      · simp [observe, returnInstruction, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, shifted, combined, cleared, Regs.set, s3, s2, s1]
      exact .done _
    · simp [result, s3, s2, s1, referenceMemory, writeReference, decodeField, reference, enough]
    · simp [NormalReturn, ambient, statusWord, reference, status, enough, e.running, result, s3, s2, s1,
        Flags.sub, Flags.fromResult]

theorem quic_rd16.equal : Expected := by
  exact ⟨replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay⟩

end Quic.Rd16.X86_64

#print axioms Quic.Rd16.X86_64.quic_rd16.equal

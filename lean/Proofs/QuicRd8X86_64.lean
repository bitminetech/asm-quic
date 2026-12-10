import Requirements.QuicRd8X86_64

namespace Quic.Rd8.X86_64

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
      {s with flags := Flags.sub .q (available s) 1 s.flags, rip := s.rip + 4} := by
  simp [checkAvailable, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allOnes, available, availablePtr]

private theorem branchShort (s : Cpu) (n : Word) (f : Flags) (live : s.ms = none)
    (flags : s.flags = Flags.sub .q n 1 f) (target : canonical (s.rip + 2 + 9) = true) :
    step skipShort s =
      {s with rip := if sufficient n then s.rip + 2 else s.rip + 2 + 9} := by
  change canonical (s.rip + 2#64 + 9#64) = true at target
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

private theorem value_eq (byte : BitVec 8) :
    byte.zeroExtend 64 = BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE [UInt8.ofBitVec byte]) := by
  apply BitVec.eq_of_toNat_eq
  simp [EthLib.Base.ByteOrder.ofBE_eq_foldl]

private theorem replay (base : Word) (s : Cpu) (e : Entry base s) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ 6 := by
  let s1 : Cpu := {s with flags := Flags.sub .q (available s) 1 s.flags, rip := s.rip + 4}
  have h0 := cmpAvailable s e.running
  have target : canonical (s1.rip + 2 + 9) = true := by
    simpa [s1, e.pc, relativeAddress, BitVec.add_assoc] using e.canonicalCode 15 (by decide)
  have branch := branchShort s1 (available s) s.flags e.running rfl target
  by_cases enough : sufficient (available s)
  · let s2 : Cpu := {s1 with rip := s1.rip + 2}
    let a := s.mem.read (input s)
    let s3 : Cpu := {s2 with regs := {s2.regs with rax := a.zeroExtend 64}, rip := s2.rip + 3}
    let s4 : Cpu := {s3 with mem := s.mem.writeSize .q (output s) s3.regs.rax, rip := s3.rip + 3}
    let s5 := cleared s4
    let result : Cpu := {s5 with regs := {s5.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
    have h1 : step skipShort s1 = s2 := by simpa [enough, s2] using branch
    have h2 : step loadFirst s2 = s3 := by
      simpa [loadFirst, s2, s1, s3, Regs.set, input, a, show ((0 : Int) : Word) = 0#64 from rfl] using byteLoad s2 0 3 .rax e.running
    have h3 : step storeOutput s3 = s4 := storeWord s3 e.running
    have h4 : step clearStatus s4 = s5 := clearRax s4 e.running
    have preservedRet := output_preserves_return s.mem (output s) s.regs.rsp s3.regs.rax
      (fun i j hi hj eq => e.separateRet j hj i hi eq.symm)
    have h5 : step returnInstruction s5 = result := by
      have stk : s5.mem.readSize .q s5.regs.rsp = s.mem.readSize .q s.regs.rsp := preservedRet
      rw [ret s5 e.running (by rw [stk]; exact e.returnAddress), stk]
      rfl
    have imageOut := stableImage base (output s) s3.regs.rax s.mem e.image
      (fun i hi j hj eq => e.separateCode j hj i hi eq.symm)
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_true, List.cons_append, List.nil_append]
      refine fetchedAt (s := s) (i := checkAvailable) 0 e.image e.running ?_ (by decide +kernel) ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set]
      · simp [observe, checkAvailable, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set]
      refine fetchedAt (s := s1) (i := skipShort) 4 e.image (show s1.ms = none from e.running) ?_ (by decide +kernel) ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s1]
      · simp [observe, skipShort, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s1]
      refine fetchedAt (s := s2) (i := loadFirst) 6 e.image (show s2.ms = none from e.running) ?_ (by decide +kernel) ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s2, s1]
      · simp [observe, loadFirst, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s2, s1]
      refine fetchedAt (s := s3) (i := storeOutput) 9 e.image (show s3.ms = none from e.running) ?_ (by decide +kernel) ?_ h3 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s3, s2, s1]
      · simp [observe, storeOutput, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s3, s2, s1]
      refine fetchedAt (s := s4) (i := clearStatus) 12 imageOut (show s4.ms = none from e.running) ?_ (by decide +kernel) ?_ h4 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s4, s3, s2, s1]
      · simp [observe, clearStatus, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s4, s3, s2, s1]
      refine fetchedAt (s := s5) (i := returnInstruction) 14 imageOut (show s5.ms = none from e.running) ?_ (by decide +kernel) ?_ h5 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s5, s4, s3, s2, s1]
      · simp [observe, returnInstruction, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s5, s4, s3, s2, s1]
      exact .done _
    · simpa [result, s5, s4, cleared, Cpu.undefBit, referenceMemory, writeReference,
        decodeField, reference, enough, a] using congrArg (s.mem.writeSize .q (output s)) (value_eq a)
    · simp [NormalReturn, ambient, statusWord, reference, status, enough, e.running, result, s5, s4,
        s3, s2, s1, cleared, Cpu.undefBit, Regs.get, Regs.set,
        Flags.logic, Flags.fromResult, Flags.sub]
  · let s2 : Cpu := {s1 with rip := s1.rip + 2 + 9}
    let s3 : Cpu := {s2 with regs := {s2.regs with rax := 2}, rip := s2.rip + 5}
    let result : Cpu := {s3 with regs := {s3.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}
    have h1 : step skipShort s1 = s2 := by simpa [enough, s2] using branch
    have h2 : step shortStatus s2 = s3 := shortCode s2 e.running
    have h3 : step returnInstruction s3 = result := ret s3 e.running e.returnAddress
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_false, List.cons_append, List.nil_append]
      refine fetchedAt (s := s) (i := checkAvailable) 0 e.image e.running ?_ (by decide +kernel) ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set]
      · simp [observe, checkAvailable, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set]
      refine fetchedAt (s := s1) (i := skipShort) 4 e.image (show s1.ms = none from e.running) ?_ (by decide +kernel) ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s1]
      · simp [observe, skipShort, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s1]
      refine fetchedAt (s := s2) (i := shortStatus) 15 e.image (show s2.ms = none from e.running) ?_ (by decide +kernel) ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, Cpu.undefBit, cleared, Regs.set, s2, s1]
      · simp [observe, shortStatus, relativeAddress, e.pc, BitVec.add_assoc,
          input, availablePtr, output, Ea.addr, Ea.offset, Regs.get, Cpu.undefBit, cleared, Regs.set, s2, s1]
      refine fetchedAt (s := s3) (i := returnInstruction) 20 e.image e.running ?_ (by decide +kernel) ?_ h3 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, s3, s2, s1]
      · simp [observe, returnInstruction, relativeAddress, e.pc, BitVec.add_assoc, s3, s2, s1]
      exact .done _
    · simp [result, s3, s2, s1, referenceMemory, writeReference, decodeField, reference, enough]
    · simp [NormalReturn, ambient, statusWord, reference, status, enough, e.running, result, s3, s2, s1,
        Flags.sub, Flags.fromResult]

theorem quic_rd8.equal : Expected := by
  exact ⟨replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay⟩

end Quic.Rd8.X86_64

#print axioms Quic.Rd8.X86_64.quic_rd8.equal

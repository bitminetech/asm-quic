import Models.QuicPut24X86_64
import Proofs.QuicPut24Reference

namespace Quic.Put24.X86_64
open X86

/-- The first instruction loads the portable input word. -/
theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ s
    after.regs = { s.regs with rcx := s.mem.readSize .q s.regs.rdi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView]




/-- Copying ECX into EAX zero-extends the low word. -/
theorem copy_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ s
    after.regs = { s.regs with rax := s.regs.rcx &&& 0xffffffff#64 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

/-- A 32-bit logical right shift retains the shifted low word in RAX. -/
theorem shift16_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .d (.reg .rax) (.imm8 16), 3⟩ s
    after.regs = { s.regs with rax := ((s.regs.rax.truncate 32 >>> 16).zeroExtend 64) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg,
    Regs.get, Value.trunc, Size.mask, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]
  congr 1
  have mask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && Nat.testBit (2 ^ 32 - 1) i) = decide (i < 32)
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h, show i < 32 → i < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
  intro _
  by_cases h : 16 + i < 32
  · simp [h, show i < 32 by omega, show 16 + i < 64 by omega]
  · simp [h]

/-- A 32-bit logical right shift retains the shifted low word in RAX. -/
theorem shift8_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩ s
    after.regs = { s.regs with rax := ((s.regs.rax.truncate 32 >>> 8).zeroExtend 64) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg,
    Regs.get, Value.trunc, Size.mask, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]
  congr 1
  have mask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && Nat.testBit (2 ^ 32 - 1) i) = decide (i < 32)
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h, show i < 32 → i < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
  intro _
  by_cases h : 8 + i < 32
  · simp [h, show i < 32 by omega, show 8 + i < 64 by omega]
  · simp [h]

/-- A byte store changes the selected output byte and advances the IP. -/
theorem store_effect (s : Cpu) (running : s.ms = none) (offset : Val) (length : Nat) :
    let after := step ⟨.mov .b (.mem (output offset)) (.reg .rax), length⟩ s
    after.mem = s.mem.write (s.regs.rsi + offset) (s.regs.rax.setWidth 8) ∧
    after.rip = s.rip + BitVec.ofNat 64 length ∧ after.regs = s.regs ∧ after.ms = none := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, output, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Value.trunc,
    Size.mask, low]


/-- The final byte store uses the low byte of RCX. -/
theorem store_last_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .b (.mem (output 2)) (.reg .rcx), 3⟩ s
    after.mem = s.mem.write (s.regs.rsi + 2) (s.regs.rcx.setWidth 8) ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, output, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Value.trunc,
    Size.mask, low]

/-- Clearing EAX returns success without a memory access. -/
theorem status_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]

/-- Return reads the caller's stack continuation and restores the stack pointer. -/
theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]


/-- Scoped straight-line body claim; return and fetch are separate obligations. -/
theorem body_effect (s : Cpu) (running : s.ms = none) :
    let value := s.mem.readSize .q s.regs.rdi
    let final := executeBody s
    final.mem = ((s.mem.write s.regs.rsi ((value >>> 16).truncate 8)).write
      (s.regs.rsi + 1) ((value >>> 8).truncate 8)).write
      (s.regs.rsi + 2) (value.truncate 8) ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp ∧ final.ms = none ∧
    final.regs = {s.regs with rax := 0, rcx := value} := by
  let s1 := step instructions[0]! s
  let s2 := step instructions[1]! s1
  let s3 := step instructions[2]! s2
  let s4 := step instructions[3]! s3
  let s5 := step instructions[4]! s4
  let s6 := step instructions[5]! s5
  let s7 := step instructions[6]! s6
  let s8 := step instructions[7]! s7
  have h1 := load_effect s running
  have h2 := copy_effect s1 (by simpa [s1, instructions] using h1.2.2.2)
  have h3 := shift16_effect s2 (by simpa [s2, instructions] using h2.2.2.2)
  have h4 := store_effect s3 (by simpa [s3, instructions] using h3.2.2.2) 0 2
  have h5 := copy_effect s4 (by simpa [s4, instructions] using h4.2.2.2)
  have h6 := shift8_effect s5 (by simpa [s5, instructions] using h5.2.2.2)
  have h7 := store_effect s6 (by simpa [s6, instructions] using h6.2.2.2) 1 3
  have h8 := store_last_effect s7 (by simpa [s7, instructions] using h7.2.2.2)
  have h9 := status_effect s8 (by simpa [s8, instructions] using h8.2.2.2)
  have mask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && Nat.testBit (2 ^ 32 - 1) i) = decide (i < 32)
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h, show i < 32 → i < 64 by omega]
  have clip16 (v : BitVec 64) :
      (((v.truncate 32).zeroExtend 64 &&& 0xffffffff#64) >>> 16).truncate 8 = (v >>> 16).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
    intro hi
    simp [show 16 + i < 32 by omega, show 16 + i < 64 by omega]
  have clip8 (v : BitVec 64) :
      (((v.truncate 32).zeroExtend 64 &&& 0xffffffff#64) >>> 8).truncate 8 = (v >>> 8).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
    intro hi
    simp [show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  simp_all [executeBody, instructions, s1, s2, s3, s4, s5, s6, s7, s8]



theorem whole_call (s : Cpu) (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    let value := s.mem.readSize .q s.regs.rdi
    let final := execute s
    final.mem = ((s.mem.write s.regs.rsi ((value >>> 16).truncate 8)).write
      (s.regs.rsi + 1) ((value >>> 8).truncate 8)).write
      (s.regs.rsi + 2) (value.truncate 8) ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
    final.rip = final.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
    final.regs = {s.regs with rax := 0, rcx := value, rsp := s.regs.rsp + 8} := by
  have body := body_effect s running
  have ret := return_effect (executeBody s) body.2.2.2.1 (by simpa [body.2.2.1] using target)
  simp_all [execute]


/-- Modeled direct execution writes the pinned EthLib reference bytes. -/
theorem whole_call_reference (s : Cpu) (value : UInt64) (running : s.ms = none)
    (input : s.mem.readSize .q s.regs.rdi = value.toBitVec)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    (execute s).mem = writeBytes s.mem s.regs.rsi ((encode value).map UInt8.toBitVec) := by
  have effect := (whole_call s running target).1
  rw [reference_bits]
  simpa [writeBytes, input, BitVec.add_assoc] using effect


/-- The modeled call does not change bytes outside the three-byte output. -/
theorem whole_call_frame (s : Cpu) (address : Val) (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true)
    (d0 : address ≠ s.regs.rsi)
    (d1 : address ≠ s.regs.rsi + 1)
    (d2 : address ≠ s.regs.rsi + 2) :
    (execute s).mem.read address = s.mem.read address := by
  rw [(whole_call s running target).1]
  simp_all [Mem.read_write_ne]


/-- An output disjoint from the return slot cannot alter the continuation. -/
theorem body_preserves_return (s : Cpu) (running : s.ms = none)
    (disjoint : ∀ i j, i < 8 → j < 3 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    (executeBody s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro i hi
  rw [(body_effect s running).1]
  have h0 := disjoint i 0 hi (by decide)
  have h1 := disjoint i 1 hi (by decide)
  have h2 := disjoint i 2 hi (by decide)
  simp_all [Mem.read_write_ne]

set_option maxHeartbeats 400000 in
/-- With a disjoint return slot, execution returns to the original continuation. -/
theorem whole_call_disjoint (s : Cpu) (running : s.ms = none)
    (disjoint : ∀ i j, i < 8 → j < 3 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    (execute s).rip = s.mem.readSize .q s.regs.rsp := by
  have same := body_preserves_return s running disjoint
  have valid : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true := by
    rwa [same]
  have body := body_effect s running
  have live : (executeBody s).ms = none := body.2.2.2.1
  have stack : (executeBody s).regs.rsp = s.regs.rsp := body.2.2.1
  have ret := return_effect (executeBody s) live (by simpa only [stack] using valid)
  change (step ⟨.ret, 1⟩ (executeBody s)).rip = s.mem.readSize .q s.regs.rsp
  rw [ret.1, stack, same]

/-- The candidate address map fetches every listed instruction at its offset. -/
theorem program_fetch (base : Val) (i : Nat) (bound : i < 10) :
    (program base).at? (base + BitVec.ofNat 64 offsets[i]!) = some instructions[i]! := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h <;>
    subst i <;> simp [program, offsets, instructions, Program.at?]

theorem status_rip (s : Cpu) (running : s.ms = none) :
    (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).rip = s.rip + 2 := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]

theorem straight_step (s : Cpu) (running : s.ms = none) (i : Nat) (bound : i < 9) :
    (step instructions[i]! s).rip = s.rip + BitVec.ofNat 64 instructions[i]!.len ∧
    (step instructions[i]! s).ms = none := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h <;> subst i
  · exact ⟨(load_effect s running).2.1, (load_effect s running).2.2.2⟩
  · exact ⟨(copy_effect s running).2.1, (copy_effect s running).2.2.2⟩
  · exact ⟨(shift16_effect s running).2.1, (shift16_effect s running).2.2.2⟩
  · exact ⟨(store_effect s running 0 2).2.1, (store_effect s running 0 2).2.2.2⟩
  · exact ⟨(copy_effect s running).2.1, (copy_effect s running).2.2.2⟩
  · exact ⟨(shift8_effect s running).2.1, (shift8_effect s running).2.2.2⟩
  · exact ⟨(store_effect s running 1 3).2.1, (store_effect s running 1 3).2.2.2⟩
  · exact ⟨(store_last_effect s running).2.1, (store_last_effect s running).2.2.2⟩
  · exact ⟨status_rip s running, (status_effect s running).2.2⟩

theorem straight_address_registers (s : Cpu) (running : s.ms = none) (i : Nat) (bound : i < 9) :
    (step instructions[i]! s).regs.rdi = s.regs.rdi ∧
    (step instructions[i]! s).regs.rsi = s.regs.rsi ∧
    (step instructions[i]! s).regs.rsp = s.regs.rsp := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h <;> subst i
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (load_effect s running).1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (copy_effect s running).1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (shift16_effect s running).1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (store_effect s running 0 2).2.2.1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (copy_effect s running).1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (shift8_effect s running).1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (store_effect s running 1 3).2.2.1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (store_last_effect s running).2.2.1
  · simpa [instructions] using congrArg (fun r => (r.rdi, r.rsi, r.rsp)) (status_effect s running).1

theorem offset_next (i : Nat) (bound : i < 9) :
    BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 instructions[i]!.len =
      BitVec.ofNat 64 offsets[i + 1]! := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h <;>
    subst i <;> rfl

theorem prefix_entry (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) (i : Nat) (bound : i < 10) :
    (prefixState s i).rip = base + BitVec.ofNat 64 offsets[i]! ∧
    (prefixState s i).ms = none := by
  induction i with
  | zero => simpa [prefixState, offsets] using And.intro entry running
  | succ i ih =>
    have prev := ih (by omega)
    have hstep := straight_step (prefixState s i) prev.2 i (by omega)
    constructor
    · change (step instructions[i]! (prefixState s i)).rip = _
      rw [hstep.1, prev.1, BitVec.add_assoc, offset_next i (by omega)]
    · exact hstep.2

theorem prefix_address_registers (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) (i : Nat) (bound : i < 10) :
    (prefixState s i).regs.rdi = s.regs.rdi ∧
    (prefixState s i).regs.rsi = s.regs.rsi ∧
    (prefixState s i).regs.rsp = s.regs.rsp := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    have prev := ih (by omega)
    have live := (prefix_entry base s entry running i (by omega)).2
    have stepRegs := straight_address_registers (prefixState s i) live i (by omega)
    exact ⟨stepRegs.1.trans prev.1, stepRegs.2.1.trans prev.2.1, stepRegs.2.2.trans prev.2.2⟩

/-- A conditional replay through the pinned program-indexed driver. Each
    premise names an actual fetch and the running state at that fetch. -/
theorem replay_prefix (base : Val) (s : Cpu) (n : Nat)
    (ready : ∀ i, i < n → (prefixState s i).stopped = false ∧
      (program base).at? (prefixState s i).rip = some instructions[i]!) :
    runP (program base) n s = prefixState s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i h => ready i (Nat.lt_succ_of_lt h))
    have next := ready n (Nat.lt_succ_self n)
    rw [runP_add, prev]
    simp [runP, stepP, next.1, next.2, prefixState]

theorem replay_call (base : Val) (s : Cpu)
    (ready : ∀ i, i < 10 → (prefixState s i).stopped = false ∧
      (program base).at? (prefixState s i).rip = some instructions[i]!) :
    runP (program base) 10 s = execute s := by
  rw [replay_prefix base s 10 ready]
  rfl

/-- Actual program-indexed replay from a running entry at the candidate base. -/
theorem replay_from_entry (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) : runP (program base) 10 s = execute s := by
  apply replay_call
  intro i bound
  have state := prefix_entry base s entry running i bound
  constructor
  · simp [Cpu.stopped, state.2]
  · rw [state.1]
    exact program_fetch base i bound

/-- The PC observed before each actual program-indexed step. -/
def modeledPCs (base : Val) (s : Cpu) : List Val :=
  (List.range 10).map fun i => (runP (program base) i s).rip

theorem run_to_prefix (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) (i : Nat) (bound : i < 10) :
    runP (program base) i s = prefixState s i := by
  apply replay_prefix
  intro j hj
  have state := prefix_entry base s entry running j (by omega)
  constructor
  · simp [Cpu.stopped, state.2]
  · rw [state.1]
    exact program_fetch base j (by omega)

/-- Effective addresses read from the actual pre-instruction states. -/
def modeledDataAddresses (base : Val) (s : Cpu) : List Val :=
  [(runP (program base) 0 s).regs.rdi,
   (runP (program base) 3 s).regs.rsi,
   (runP (program base) 6 s).regs.rsi + 1,
   (runP (program base) 7 s).regs.rsi + 2,
   (runP (program base) 9 s).regs.rsp]

theorem modeled_data_addresses_from_entry (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) :
    modeledDataAddresses base s = [s.regs.rdi, s.regs.rsi, s.regs.rsi + 1,
      s.regs.rsi + 2, s.regs.rsp] := by
  simp only [modeledDataAddresses,
    run_to_prefix base s entry running 0 (by decide),
    run_to_prefix base s entry running 3 (by decide),
    run_to_prefix base s entry running 6 (by decide),
    run_to_prefix base s entry running 7 (by decide),
    run_to_prefix base s entry running 9 (by decide)]
  rw [(prefix_address_registers base s entry running 0 (by decide)).1,
    (prefix_address_registers base s entry running 3 (by decide)).2.1,
    (prefix_address_registers base s entry running 6 (by decide)).2.1,
    (prefix_address_registers base s entry running 7 (by decide)).2.1,
    (prefix_address_registers base s entry running 9 (by decide)).2.2]

theorem modeled_pcs_from_entry (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none) :
    modeledPCs base s = offsets.map (fun off => base + BitVec.ofNat 64 off) := by
  have expected : offsets.map (fun off => base + BitVec.ofNat 64 off) =
      (List.range 10).map (fun i => base + BitVec.ofNat 64 offsets[i]!) := by rfl
  rw [expected]
  apply List.map_congr_left
  intro i member
  have bound : i < 10 := List.mem_range.mp member
  have ready : ∀ j, j < i → (prefixState s j).stopped = false ∧
      (program base).at? (prefixState s j).rip = some instructions[j]! := by
    intro j hj
    have state := prefix_entry base s entry running j (by omega)
    constructor
    · simp [Cpu.stopped, state.2]
    · rw [state.1]
      exact program_fetch base j (by omega)
  change (runP (program base) i s).rip = _
  rw [replay_prefix base s i ready]
  exact (prefix_entry base s entry running i bound).1

/-- The fetched candidate execution has the direct-call memory, register,
    status and continuation effects. Artifact binding remains separate. -/
theorem fetched_call_effect (base : Val) (s : Cpu) (entry : s.rip = base)
    (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    let value := s.mem.readSize .q s.regs.rdi
    let final := runP (program base) 10 s
    final.mem = ((s.mem.write s.regs.rsi ((value >>> 16).truncate 8)).write
      (s.regs.rsi + 1) ((value >>> 8).truncate 8)).write
      (s.regs.rsi + 2) (value.truncate 8) ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
    final.rip = final.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
    final.regs = {s.regs with rax := 0, rcx := value, rsp := s.regs.rsp + 8} := by
  rw [replay_from_entry base s entry running]
  exact whole_call s running target

theorem fetched_call_reference (base : Val) (s : Cpu) (value : UInt64)
    (entry : s.rip = base) (running : s.ms = none)
    (input : s.mem.readSize .q s.regs.rdi = value.toBitVec)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    (runP (program base) 10 s).mem =
      writeBytes s.mem s.regs.rsi ((encode value).map UInt8.toBitVec) := by
  rw [replay_from_entry base s entry running]
  exact whole_call_reference s value running input target

theorem fetched_call_frame (base : Val) (s : Cpu) (address : Val)
    (entry : s.rip = base) (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true)
    (d0 : address ≠ s.regs.rsi) (d1 : address ≠ s.regs.rsi + 1)
    (d2 : address ≠ s.regs.rsi + 2) :
    (runP (program base) 10 s).mem.read address = s.mem.read address := by
  rw [replay_from_entry base s entry running]
  exact whole_call_frame s address running target d0 d1 d2

end Quic.Put24.X86_64

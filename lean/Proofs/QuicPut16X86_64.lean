import Models.QuicPut16X86_64
import Reference.QuicPut16

namespace Quic.Put16.X86_64
open X86

/-- The recorded offsets are covered by the scoped decoder. -/
theorem decode_bytes : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

/-- The first instruction reads four input bytes into ECX. -/
theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩ s
    after.regs = { s.regs with rcx := (s.mem.readSize .d s.regs.rdi) &&& 0xffffffff#64 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Value.trunc, Size.mask]

/-- Rotating the low word uses the pinned x86 rotate operation. -/
theorem rotate_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩ s
    after.regs = { s.regs with rcx := (Value.writeView .w s.regs.rcx
      (Flags.rotResult .rol .w (Value.trunc .w s.regs.rcx) s.flags.cf 8)) } ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Flags.rotMasked, Flags.rotReduced,
    Size.bits, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- A word rotation by eight swaps its two low bytes. -/
theorem rotate_swaps_bytes (v : Val) (cf : Bool) :
    (Flags.rotResult .rol .w v cf 8).truncate 16 =
      (v.truncate 8 ++ (v >>> 8).truncate 8) := by
  have mask (j : Nat) : (65535#64).getLsbD j = decide (j < 16) := by
    change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 16 <;> simp [h, show j < 16 → j < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_append]
  simp only [Flags.rotResult, Value.trunc, Size.bits, Size.mask, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  intro bound
  by_cases h : i < 8
  · simp [mask, h, bound, show 8 + i < 16 by omega]
  · have lo : 8 ≤ i := by omega
    simp [mask, h, bound, show i < 64 by omega, show ¬8 + i < 16 by omega,
      show i - 8 < 16 by omega, show i - 8 < 8 by omega]

/-- The word store writes only the two output bytes. -/
theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .w (.mem {base := some .rsi}) (.reg .rcx), 3⟩ s
    after.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w s.regs.rcx) ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, Ea.addr, Ea.offset]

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


set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The four-instruction body composes the load, rotate, store and status. -/
theorem body_effect (s : Cpu) (running : s.ms = none) :
    let value := s.mem.readSize .d s.regs.rdi &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) s.flags.cf 8)
    let final := executeBody s
    final.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w rotated) ∧
    final.regs = {s.regs with rcx := rotated, rax := 0} ∧ final.ms = none := by
  let s1 := step instructions[0]! s
  let s2 := step instructions[1]! s1
  let s3 := step instructions[2]! s2
  have h1 := load_effect s running
  have h2 := rotate_effect s1 (by simpa [s1, instructions] using h1.2.2.2)
  have h3 := store_effect s2 (by simpa [s2, instructions] using h2.2.2.2)
  have h4 := status_effect s3 (by simpa [s3, instructions] using h3.2.2.2)
  simp_all [executeBody, instructions, s1, s2, s3, Flags.rotResult]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The modeled body and return compose when the resulting return target is canonical. -/
theorem whole_call (s : Cpu) (running : s.ms = none)
    (target : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true) :
    let value := s.mem.readSize .d s.regs.rdi &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) s.flags.cf 8)
    let final := execute s
    final.mem = s.mem.writeSize .w s.regs.rsi (Value.trunc .w rotated) ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
    final.rip = final.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  have body := body_effect s running
  have ret := return_effect (executeBody s) body.2.2 (by simpa [body.2.1] using target)
  have exec : execute s = step ⟨.ret, 1⟩ (executeBody s) := by rfl
  rw [exec]
  simp_all

/-- Writing `n` bytes leaves an address outside that span unchanged. -/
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

/-- The output store leaves every byte outside its two-byte region unchanged. -/
theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 2 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .w output value).read address = m.read address := by
  exact writeN_frame m output address value 2 outside

/-- A disjoint output cannot alter the return address on the stack. -/
theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 2 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .w output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- Output separated from the stack preserves the original return target. -/
theorem whole_call_disjoint (s : Cpu) (running : s.ms = none)
    (disjoint : ∀ i j, i < 8 → j < 2 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    (execute s).rip = s.mem.readSize .q s.regs.rsp ∧
    (execute s).regs.rsp = s.regs.rsp + 8 ∧ (execute s).regs.rax = 0 ∧ (execute s).ms = none := by
  have same : (executeBody s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [(body_effect s running).1]
    exact output_preserves_return _ _ _ _ disjoint
  have valid : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true := by rwa [same]
  have call := whole_call s running valid
  have body := body_effect s running
  have eq : (execute s).mem = (executeBody s).mem := by rw [call.1, body.1]
  exact ⟨by rw [call.2.2.2.1, eq, same], call.2.2.1, call.2.1, call.2.2.2.2⟩

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem first_output_byte (m : Mem) (a : Val) (cf : Bool) :
    let value := m.readSize .d a &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) cf 8)
    (Value.trunc .w rotated).setWidth 8 = m.read (a + 1) := by
  have mask32 (j : Nat) : (4294967295#64).getLsbD j = decide (j < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 32 <;> simp [h, show j < 32 → j < 64 by omega]
  have mask16 (j : Nat) : (65535#64).getLsbD j = decide (j < 16) := by
    change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 16 <;> simp [h, show j < 16 → j < 64 by omega]
  have mask8 (j : Nat) : (255#8).getLsbD j = decide (j < 8) := by
    change (BitVec.ofNat 8 (2 ^ 8 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [Value.trunc, Value.writeView, Flags.rotResult, Size.mask, Size.bits,
    Mem.readSize, Size.bytes, Mem.readN, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  intro bound
  simp [← BitVec.getLsbD_eq_getElem, mask32, mask16, mask8, bound, show 8 + i < 64 by omega,
    show 8 + i < 32 by omega, show 8 + i < 16 by omega, show ¬8 + i < 8 by omega,
    show i < 64 by omega]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem second_output_byte (m : Mem) (a : Val) (cf : Bool) :
    let value := m.readSize .d a &&& 0xffffffff#64
    let rotated := Value.writeView .w value (Flags.rotResult .rol .w (Value.trunc .w value) cf 8)
    ((Value.trunc .w rotated) >>> 8).setWidth 8 = m.read a := by
  have mask32 (j : Nat) : (4294967295#64).getLsbD j = decide (j < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 32 <;> simp [h, show j < 32 → j < 64 by omega]
  have mask16 (j : Nat) : (65535#64).getLsbD j = decide (j < 16) := by
    change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 16 <;> simp [h, show j < 16 → j < 64 by omega]
  have maskHigh (j : Nat) (in64 : j < 64) : (18446744073709486080#64).getLsbD j = !decide (j < 16) := by
    change (~~~(65535#64)).getLsbD j = _
    rw [BitVec.getLsbD_not, mask16]
    simp [in64]
  have mask8 (j : Nat) : (255#8).getLsbD j = decide (j < 8) := by
    change (BitVec.ofNat 8 (2 ^ 8 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [Value.trunc, Value.writeView, Flags.rotResult, Size.mask, Size.bits,
    Mem.readSize, Size.bytes, Mem.readN, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  intro bound
  simp [← BitVec.getLsbD_eq_getElem, mask32, mask16, mask8, maskHigh, bound, show 8 + i < 64 by omega,
    show 8 + i < 32 by omega, show 8 + i < 16 by omega, show ¬8 + i < 8 by omega,
    show i < 64 by omega, show i < 32 by omega, show i < 16 by omega,
    show ¬8 + (8 + i) < 16 by omega]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem body_bytes (s : Cpu) (running : s.ms = none) :
    (executeBody s).mem =
      (s.mem.write s.regs.rsi (s.mem.read (s.regs.rdi + 1))).write (s.regs.rsi + 1) (s.mem.read s.regs.rdi) := by
  rw [(body_effect s running).1]
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  rw [first_output_byte, second_output_byte]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem read64_low (m : Mem) (a : Val) : (m.readSize .q a).truncate 8 = m.read a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
theorem read64_next (m : Mem) (a : Val) : ((m.readSize .q a >>> 8).truncate 8) = m.read (a + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  intro bound
  simp [bound, show i < 64 by omega, show 8 + i < 64 by omega, show ¬8 + i < 8 by omega]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem reference_input (m : Mem) (a : Val) :
    (Quic.Put16.reference (UInt64.ofNat (m.readSize .q a).toNat)).toList =
      [UInt8.ofNat (m.read (a + 1)).toNat, UInt8.ofNat (m.read a).toNat] := by
  rw [Quic.Put16.reference_bytes]
  simp only [List.cons.injEq, and_true]
  constructor <;> apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
  all_goals simp only [UInt8.toBitVec_ofNat', BitVec.getLsbD_ofNat]
  all_goals simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (m.readSize .q a).isLt]
  all_goals intro bound
  · change (decide (i < 8) && ((m.readSize .q a).toNat / 256).testBit i) = _
    rw [show 256 = 2 ^ 8 by decide, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    have same := congrArg (fun b : BitVec 8 => b.getLsbD i) (read64_next m a)
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bound] at same
    simpa [bound, Nat.add_comm, BitVec.testBit_toNat, ← BitVec.getLsbD_eq_getElem] using same
  · change (decide (i < 8) && (m.readSize .q a).toNat.testBit i) = _
    rw [BitVec.testBit_toNat]
    have same := congrArg (fun b : BitVec 8 => b.getLsbD i) (read64_low m a)
    simp [BitVec.getLsbD_setWidth, bound] at same
    simpa [bound, Nat.add_comm, BitVec.testBit_toNat, ← BitVec.getLsbD_eq_getElem] using same

theorem fetch_at (s : Cpu) (base : Val) (offset : Nat)
    (image : memoryImage base s.mem = bytes)
    (ip : s.rip = base + BitVec.ofNat 64 offset)
    (offsetFits : offset < 2 ^ 64) :
    fetch base s = decode (bytes.drop offset) := by
  unfold fetch
  rw [image, ip, BitVec.add_comm base (BitVec.ofNat 64 offset), BitVec.add_sub_cancel]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits]

/-- A disjoint output store leaves the instruction image unchanged. -/
theorem output_preserves_image (m : Mem) (base output value : Val)
    (disjoint : ∀ i j, i < bytes.length → j < 2 →
      base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .w output value) = memoryImage base m := by
  simp only [memoryImage]
  apply List.map_congr_left
  intro i hi
  have bound : i < bytes.length := List.mem_range.mp hi
  rw [writeOutput_frame m output _ value (fun j hj => disjoint i j bound hj)]


set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem prefix_before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 3) :
    (executePrefix n s).mem = s.mem ∧ (executePrefix n s).ms = none ∧
      (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [executePrefix, instructions, offsets, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.rotMasked, Flags.rotReduced,
      Size.bits, BitVec.add_assoc]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem executePrefix_step (s : Cpu) (n : Nat) (hn : n < 5) :
    executePrefix (n + 1) s = step (instructions[n]!) (executePrefix n s) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp only [executePrefix, instructions, List.take, List.foldl, List.getElem!_cons_zero,
      List.getElem!_cons_succ]

theorem runFetched_ready (s : Cpu) (base : Val)
    (ready : ∀ n, n < 5 → fetch base (executePrefix n s) = some (instructions[n]!))
    (n : Nat) (hn : n ≤ 5) : runFetched base s n = some (executePrefix n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 5 := by omega
    have previous := ih (by omega)
    have next := ready n hn'
    simp [runFetched, previous, next, executePrefix_step s n hn']

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem status_ip (s : Cpu) (live : s.ms = none) :
    (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).rip = s.rip + 2#64 := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc,
    Value.writeView, Flags.logic, Flags.fromResult]

theorem fetch_after_store (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = bytes) (ip : s.rip = base)
    (disjoint : ∀ i j, i < bytes.length → j < 2 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    fetch base (executePrefix 3 s) = some (instructions[3]!) ∧
      fetch base (executePrefix 4 s) = some (instructions[4]!) := by
  have prior := prefix_before_store s live 2 (by decide)
  have hstore := store_effect (executePrefix 2 s) prior.2.1
  have step3 := executePrefix_step s 2 (by decide)
  have step4 := executePrefix_step s 3 (by decide)
  have live3 : (executePrefix 3 s).ms = none := by
    rw [step3]
    simpa [instructions] using hstore.2.2.2
  have status := status_effect (executePrefix 3 s) live3
  have mem43 : (executePrefix 4 s).mem = (executePrefix 3 s).mem := by
    rw [step4]
    simpa [instructions] using status.2.1
  have body4 : executePrefix 4 s = executeBody s := by rfl
  have image4 : memoryImage base (executePrefix 4 s).mem = bytes := by
    rw [body4, (body_effect s live).1, output_preserves_image _ _ _ _ disjoint, image]
  have image3 : memoryImage base (executePrefix 3 s).mem = bytes := by rw [← mem43, image4]
  have ip3 : (executePrefix 3 s).rip = base + 9#64 := by
    rw [step3]
    have h := hstore.2.1
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ] at h ⊢
    rw [h, prior.2.2, ip]
    simp [offsets, BitVec.add_assoc]
  have ip4 : (executePrefix 4 s).rip = base + 11#64 := by
    rw [step4]
    simp only [instructions, List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [status_ip _ live3, ip3]
    simp [BitVec.add_assoc]
  constructor
  · rw [fetch_at _ base 9 image3 ip3 (by decide)]
    rfl
  · rw [fetch_at _ base 11 image4 ip4 (by decide)]
    rfl

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem fetch_before_store (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = bytes) (ip : s.rip = base)
    (n : Nat) (hn : n < 3) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  have facts := prefix_before_store s live n hn
  have image' : memoryImage base (executePrefix n s).mem = bytes := by rw [facts.1, image]
  have ip' : (executePrefix n s).rip = base + BitVec.ofNat 64 (offsets[n]!) := by rw [facts.2.2, ip]
  have offsetFits : offsets[n]! < 2 ^ 64 := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  rw [fetch_at _ base _ image' ip' offsetFits]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem runFetched_call (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = bytes) (ip : s.rip = base)
    (disjoint : ∀ i j, i < bytes.length → j < 2 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    runFetched base s 5 = some (execute s) := by
  have ready : ∀ n, n < 5 → fetch base (executePrefix n s) = some (instructions[n]!) := by
    intro n hn
    by_cases before : n < 3
    · exact fetch_before_store s base live image ip n before
    · have cases : n = 3 ∨ n = 4 := by omega
      rcases cases with rfl | rfl
      · exact (fetch_after_store s base live image ip disjoint).1
      · exact (fetch_after_store s base live image ip disjoint).2
  have full := runFetched_ready s base ready 5 (by decide)
  simpa [executePrefix, execute, instructions] using full

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- Scoped fetched execution returns and writes the pinned reference bytes. -/
theorem fetched_reference (s : Cpu) (base : Val) (live : s.ms = none)
    (image : memoryImage base s.mem = bytes) (ip : s.rip = base)
    (codeDisjoint : ∀ i j, i < bytes.length → j < 2 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (stackDisjoint : ∀ i j, i < 8 → j < 2 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, runFetched base s 5 = some final ∧
      final.mem = (s.mem.write s.regs.rsi (s.mem.read (s.regs.rdi + 1))).write
        (s.regs.rsi + 1) (s.mem.read s.regs.rdi) ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.regs.rax = 0 ∧ final.ms = none ∧
      (Quic.Put16.reference (UInt64.ofNat (s.mem.readSize .q s.regs.rdi).toNat)).toList =
        [UInt8.ofNat (s.mem.read (s.regs.rdi + 1)).toNat, UInt8.ofNat (s.mem.read s.regs.rdi).toNat] := by
  have same : (executeBody s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [(body_effect s live).1]
    exact output_preserves_return _ _ _ _ stackDisjoint
  have valid : canonical ((executeBody s).mem.readSize .q s.regs.rsp) = true := by rwa [same]
  have call := whole_call s live valid
  have returnOK := whole_call_disjoint s live stackDisjoint target
  have body := body_effect s live
  have mem : (execute s).mem = (executeBody s).mem := by rw [call.1, body.1]
  exact ⟨execute s, runFetched_call s base live image ip codeDisjoint,
    mem.trans (body_bytes s live), returnOK.1, returnOK.2.1, returnOK.2.2.1,
    returnOK.2.2.2, reference_input s.mem s.regs.rdi⟩

end Quic.Put16.X86_64

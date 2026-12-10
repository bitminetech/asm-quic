import Requirements.QuicRecordAtX86_64Equal
import Std.Tactic.BVDecide
import Proofs.QuicRecordAtReference

namespace Quic.RecordAt.X86_64

open X86

set_option linter.unusedSimpArgs false

theorem decode_image : offsets.map (fun offset => decode (byteImage.drop offset)) =
    instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [byteImage.length] := by
  decide +kernel

theorem storeOutput_effect (s : Cpu) (live : s.ms = none) :
    (step storeOutput s).mem = s.mem.writeSize .q s.regs.rdx s.regs.rax ∧
      (step storeOutput s).regs = s.regs ∧ (step storeOutput s).ms = none := by
  simp [storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  rw [full]

theorem clearStatus_effect (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).regs = {s.regs with rax := 0} ∧
      (step clearStatus s).mem = s.mem ∧ (step clearStatus s).ms = none := by
  simp [clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    (step returnInstruction s).rip = s.mem.readSize .q s.regs.rsp ∧
      (step returnInstruction s).mem = s.mem ∧
      (step returnInstruction s).regs = {s.regs with rsp := s.regs.rsp + 8} ∧
      (step returnInstruction s).ms = none := by
  simp [returnInstruction, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]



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

theorem fetch_at (s : Cpu) (base : Val) (offset : Nat)
    (image : memoryImage base s.mem = byteImage)
    (ip : s.rip = base + BitVec.ofNat 64 offset)
    (offsetFits : offset < 2 ^ 64) :
    fetch base s = decode (byteImage.drop offset) := by
  unfold fetch
  rw [image, ip, BitVec.add_comm base (BitVec.ofNat 64 offset), BitVec.add_sub_cancel]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits]

theorem output_preserves_image (m : Mem) (base output value : Val)
    (disjoint : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = memoryImage base m := by
  simp only [memoryImage]
  apply List.map_congr_left
  intro i hi
  have bound : i < byteImage.length := List.mem_range.mp hi
  rw [writeOutput_frame m output _ value (fun j hj => disjoint i j bound hj)]

theorem storeOutput_ip (s : Cpu) (live : s.ms = none) :
    (step storeOutput s).rip = s.rip + 3#64 := by
  simp [storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem clearStatus_ip (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).rip = s.rip + 2#64 := by
  simp [clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]

theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem mask_q (x : Val) : x &&& 18446744073709551615#64 = x :=
  BitVec.and_allOnes

private theorem mask_nat (x : Val) : x.toNat &&& 18446744073709551615 = x.toNat := by
  change x.toNat &&& (2 ^ 64 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]

private theorem selected_value (s : Cpu) (live : s.ms = none) :
    (executePrefix 7 s).regs.rax =
      let sum := s.mem.readSize .q (s.regs.rdi + 0x8a0) + s.mem.readSize .q s.regs.rsi
      let capacity := s.mem.readSize .q (s.regs.rdi + 0x898)
      let slot := if sum.toNat < capacity.toNat then sum else sum - capacity
      s.mem.readSize .q (s.regs.rdi + 0x890) + (slot <<< (7 : Nat)) := by
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
  simp [loadHead, addIndex, copySum, subtractCapacity, selectWrapped, scaleSlot, addBase,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.uval, Value.trunc, Value.writeView, Size.mask, Cc.eval,
    Value.zext, mask_nat, mask_q, Flags.shiftCount, Flags.addResult, Flags.subResult,
    Nat.not_le, BitVec.add_comm]
  split <;> simp_all [Nat.not_lt_of_ge, Nat.not_le_of_gt]

private theorem prefixSeven_reference (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    (executePrefix 7 s).regs.rax = referenceValue s := by
  rw [selected_value s e.running]
  exact offset_oneWrap _ _ _ _ e.fields

private theorem shift_preserves_direction (a res : Val) (c o af : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q a res 7 c o af f).df = f.df := rfl

private theorem prefix_before_store (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n < 8) :
    (executePrefix n s).ms = none ∧ (executePrefix n s).mem = s.mem ∧
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rdx = s.regs.rdx ∧
    (executePrefix n s).regs.rsp = s.regs.rsp ∧
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) ∧
    nonvolatile (executePrefix n s) = nonvolatile s ∧
    ambient (executePrefix n s) = ambient s := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [executePrefix, instructions, offsets, loadHead, addIndex, copySum, subtractCapacity,
      selectWrapped, scaleSlot, addBase, nonvolatile, ambient,
      step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Value.zext, Size.mask, Cc.eval, BitVec.add_assoc, mask_q, Flags.shiftCount,
      shift_preserves_direction, Flags.add, Flags.sub, Flags.fromResult]

theorem prefix_eight (s : Cpu) : executePrefix 8 s = step storeOutput (executePrefix 7 s) := by
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
theorem prefix_nine (s : Cpu) : executePrefix 9 s = step clearStatus (executePrefix 8 s) := by
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
theorem prefix_ten (s : Cpu) : executePrefix 10 s = step returnInstruction (executePrefix 9 s) := by
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]

theorem call_effect (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    (call s).mem = s.mem.writeSize .q s.regs.rdx (referenceValue s) ∧
    (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
    (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none := by
  have seven := prefix_before_store s e.running 7 (by decide)
  have value := prefixSeven_reference s base r w x e
  have store := storeOutput_effect (executePrefix 7 s) seven.1
  have eightMem : (executePrefix 8 s).mem = s.mem.writeSize .q s.regs.rdx (referenceValue s) := by
    rw [prefix_eight, store.1, seven.2.1, seven.2.2.2.2.1, value]
  have eightRegs : (executePrefix 8 s).regs = (executePrefix 7 s).regs := by
    rw [prefix_eight, store.2.1]
  have eightLive : (executePrefix 8 s).ms = none := by rw [prefix_eight, store.2.2]
  have clear := clearStatus_effect (executePrefix 8 s) eightLive
  have nineMem : (executePrefix 9 s).mem = s.mem.writeSize .q s.regs.rdx (referenceValue s) := by
    rw [prefix_nine, clear.2.1, eightMem]
  have nineRegs : (executePrefix 9 s).regs = {(executePrefix 7 s).regs with rax := 0} := by
    rw [prefix_nine, clear.1, eightRegs]
  have nineLive : (executePrefix 9 s).ms = none := by rw [prefix_nine, clear.2.2]
  have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp (referenceValue s) e.outputStack
  have target : canonical ((executePrefix 9 s).mem.readSize .q (executePrefix 9 s).regs.rsp) = true := by
    rw [nineMem, nineRegs]
    simpa [seven.2.2.2.2.2.1, stack] using e.canonicalReturn
  have ret := return_effect (executePrefix 9 s) nineLive target
  simp only [call, prefix_ten, ret.1, ret.2.1, ret.2.2.1, ret.2.2.2,
    nineMem, nineRegs, seven.2.2.2.2.2.1, stack, and_self]



private theorem prefix_late (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n = 8 ∨ n = 9) :
    (executePrefix n s).ms = none ∧
    (executePrefix n s).mem = s.mem.writeSize .q s.regs.rdx (referenceValue s) ∧
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rdx = s.regs.rdx ∧
    (executePrefix n s).regs.rsp = s.regs.rsp ∧
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) := by
  have seven := prefix_before_store s e.running 7 (by decide)
  have value := prefixSeven_reference s base r w x e
  have store := storeOutput_effect (executePrefix 7 s) seven.1
  have storeIp := storeOutput_ip (executePrefix 7 s) seven.1
  have eightLive : (executePrefix 8 s).ms = none := by rw [prefix_eight, store.2.2]
  have clear := clearStatus_effect (executePrefix 8 s) eightLive
  have clearIp := clearStatus_ip (executePrefix 8 s) eightLive
  rcases hn with rfl | rfl
  · rw [prefix_eight]
    simp [store, storeIp, seven, value, offsets, BitVec.add_assoc]
  · rw [prefix_nine, clear.1, clear.2.1, clear.2.2, clearIp, prefix_eight]
    simp [store, storeIp, seven, value, offsets, BitVec.add_assoc]
theorem fetch_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n < 10) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  have facts : memoryImage base (executePrefix n s).mem = byteImage ∧
      (executePrefix n s).rip = base + BitVec.ofNat 64 (offsets[n]!) := by
    by_cases before : n < 8
    · have f := prefix_before_store s e.running n before
      rw [f.2.1, e.image, f.2.2.2.2.2.2.1, e.ip]
      exact ⟨rfl, rfl⟩
    · have f := prefix_late s base r w x e n (by omega)
      rw [f.2.1, output_preserves_image _ _ _ _ e.outputCode, e.image,
        f.2.2.2.2.2.2, e.ip]
      exact ⟨rfl, rfl⟩
  have bound : offsets[n]! < 2 ^ 64 := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [fetch_at _ base _ facts.1 facts.2 bound]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem executePrefix_step (s : Cpu) (n : Nat) (hn : n < 10) :
    executePrefix (n + 1) s = step (instructions[n]!) (executePrefix n s) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [executePrefix, instructions, List.take, List.foldl, List.getElem!_cons_zero,
      List.getElem!_cons_succ]

theorem runFetched_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n ≤ 10) :
    runFetched base s n = some (executePrefix n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 10 := by omega
    have previous := ih (by omega)
    have next := fetch_prefix s base r w x e n hn'
    simp [runFetched, previous, next, executePrefix_step s n hn']

theorem storeOutput_ambient (s : Cpu) (live : s.ms = none) :
    ambient (step storeOutput s) = ambient s := by
  simp [ambient, storeOutput, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem clearStatus_ambient (s : Cpu) (live : s.ms = none) :
    ambient (step clearStatus s) = ambient s := by
  simp [ambient, clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc,
    Value.writeView, Flags.logic, Flags.fromResult]

theorem return_ambient (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ambient (step returnInstruction s) = ambient s := by
  simp [ambient, returnInstruction, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg,
    Cpu.readMem, Regs.get, Regs.set, target, Value.writeView]

theorem call_frames (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s := by
  have seven := prefix_before_store s e.running 7 (by decide)
  have value := prefixSeven_reference s base r w x e
  have store := storeOutput_effect (executePrefix 7 s) seven.1
  have eightLive : (executePrefix 8 s).ms = none := by rw [prefix_eight, store.2.2]
  have clear := clearStatus_effect (executePrefix 8 s) eightLive
  have nineLive : (executePrefix 9 s).ms = none := by rw [prefix_nine, clear.2.2]
  have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp (referenceValue s) e.outputStack
  have target : canonical ((executePrefix 9 s).mem.readSize .q (executePrefix 9 s).regs.rsp) = true := by
    rw [prefix_nine, clear.2.1, clear.1, prefix_eight, store.1, store.2.1,
      seven.2.1, seven.2.2.2.2.1, seven.2.2.2.2.2.1, value, stack]
    exact e.canonicalReturn
  constructor
  · have ret := return_effect (executePrefix 9 s) nineLive target
    change nonvolatile (step returnInstruction (executePrefix 9 s)) = _
    unfold nonvolatile
    rw [ret.2.2.1, prefix_nine, clear.1, prefix_eight, store.2.1]
    exact seven.2.2.2.2.2.2.2.1
  · rw [call, prefix_ten, return_ambient _ nineLive target,
      prefix_nine, clearStatus_ambient _ eightLive,
      prefix_eight, storeOutput_ambient _ seven.1, seven.2.2.2.2.2.2.2.2]



private theorem modeledTrace_fixed (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp := by
  have h1 := prefix_before_store s e.running 1 (by decide)
  have h2 := prefix_before_store s e.running 2 (by decide)
  have h3 := prefix_before_store s e.running 3 (by decide)
  have h4 := prefix_before_store s e.running 4 (by decide)
  have h5 := prefix_before_store s e.running 5 (by decide)
  have h6 := prefix_before_store s e.running 6 (by decide)
  have h7 := prefix_before_store s e.running 7 (by decide)
  have h8 := prefix_late s base r w x e 8 (by decide)
  have h9 := prefix_late s base r w x e 9 (by decide)
  change [observe instructions[0]! (executePrefix 0 s),
    observe instructions[1]! (executePrefix 1 s),
    observe instructions[2]! (executePrefix 2 s),
    observe instructions[3]! (executePrefix 3 s),
    observe instructions[4]! (executePrefix 4 s),
    observe instructions[5]! (executePrefix 5 s),
    observe instructions[6]! (executePrefix 6 s),
    observe instructions[7]! (executePrefix 7 s),
    observe instructions[8]! (executePrefix 8 s),
    observe instructions[9]! (executePrefix 9 s)] = _
  have zero : executePrefix 0 s = s := rfl
  simp [expectedTrace, observe, instructions, loadHead, addIndex, copySum, subtractCapacity,
    selectWrapped, scaleSlot, addBase, storeOutput, clearStatus, returnInstruction, zero,
    h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.1, h8.2.2.2.2.2.2, h9.2.2.2.2.2.2,
    h1.2.2.2.1, h3.2.2.1, h6.2.2.1, h7.2.2.2.2.1, h9.2.2.2.2.2.1,
    offsets, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, e.ip, Size.bytes]
theorem statusGuarantee : StatusGuarantee := by
  intro s base r w x e
  have h := call_effect s base r w x e
  exact ⟨h.2.1, h.2.2.2.2⟩

theorem referenceGuarantee : ReferenceGuarantee := by
  intro s base r w x e
  rw [(call_effect s base r w x e).1, roundtrip_readSize_writeSize_q]

theorem priorIndependent : PriorIndependent := by
  intro s t bs bt r w x hs ht same
  rw [referenceGuarantee s bs r w x hs, referenceGuarantee t bt r w x ht, same]

theorem exactEffect : ExactEffect := by
  intro s base r w x e
  exact ⟨(call_effect s base r w x e).1, (call_frames s base r w x e).2⟩

theorem accessAndFrame : AccessAndFrame := by
  intro s base r w x e
  refine ⟨modeledTrace_fixed s base r w x e, ?_⟩
  intro address outside
  rw [(call_effect s base r w x e).1]
  exact writeOutput_frame s.mem s.regs.rdx address _ outside

theorem callGuarantee : CallGuarantee := by
  intro s base r w x e
  have h := call_effect s base r w x e
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, call_frames s base r w x e⟩

theorem fetchedSteps : FetchedSteps := by
  intro s base r w x e
  exact runFetched_prefix s base r w x e 10 (by decide)

theorem publicTrace : PublicTrace := by
  intro s t base r w x hs ht input index output stack
  constructor
  · rw [modeledTrace_fixed s base r w x hs, modeledTrace_fixed t base r w x ht,
      input, index, output, stack]
  · simp [modeledTrace]

theorem traceCoverage : TraceCoverage := by
  intro s base r w x e
  exact ⟨modeledTrace_fixed s base r w x e, by simp [modeledTrace]⟩

theorem equal : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, fetchedSteps, fetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RecordAt.X86_64

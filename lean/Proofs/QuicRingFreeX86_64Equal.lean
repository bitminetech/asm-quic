import Proofs.QuicRingFreeX86_64

namespace Quic.RingFree.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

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

theorem prefix_late (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n = 5 ∨ n = 6) :
    (executePrefix n s).ms = none ∧
    (executePrefix n s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) ∧
    (executePrefix n s).regs.rdi = s.regs.rdi ∧
    (executePrefix n s).regs.rsi = s.regs.rsi ∧
    (executePrefix n s).regs.rsp = s.regs.rsp ∧
    (executePrefix n s).rip = s.rip + BitVec.ofNat 64 (offsets[n]!) := by
  have four := prefix_before_store s live 4 (by decide)
  have value := prefixFour_reference s live
  have store := storeOutput_effect (executePrefix 4 s) four.1
  have storeIp := storeOutput_ip (executePrefix 4 s) four.1
  have fiveLive : (executePrefix 5 s).ms = none := by rw [prefix_five, store.2.2]
  have clear := clearStatus_effect (executePrefix 5 s) fiveLive
  have clearIp := clearStatus_ip (executePrefix 5 s) fiveLive
  rcases hn with rfl | rfl
  · rw [prefix_five]
    simp [store, storeIp, four, value, offsets, BitVec.add_assoc]
  · rw [prefix_six, clear.1, clear.2.1, clear.2.2, clearIp, prefix_five]
    simp [store, storeIp, four, value, offsets, BitVec.add_assoc]

theorem fetch_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n < 7) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  have facts : memoryImage base (executePrefix n s).mem = byteImage ∧
      (executePrefix n s).rip = base + BitVec.ofNat 64 (offsets[n]!) := by
    by_cases before : n < 5
    · have f := prefix_before_store s e.running n before
      rw [f.2.1, e.image, f.2.2.2.2.2, e.ip]
      exact ⟨rfl, rfl⟩
    · have f := prefix_late s e.running n (by omega)
      rw [f.2.1, output_preserves_image _ _ _ _ e.outputCode, e.image,
        f.2.2.2.2.2, e.ip]
      exact ⟨rfl, rfl⟩
  have bound : offsets[n]! < 2 ^ 64 := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [fetch_at _ base _ facts.1 facts.2 bound]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem executePrefix_step (s : Cpu) (n : Nat) (hn : n < 7) :
    executePrefix (n + 1) s = step (instructions[n]!) (executePrefix n s) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [executePrefix, instructions, List.take, List.foldl, List.getElem!_cons_zero,
      List.getElem!_cons_succ]

theorem runFetched_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n ≤ 7) :
    runFetched base s n = some (executePrefix n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 7 := by omega
    have previous := ih (by omega)
    have next := fetch_prefix s base r w x e n hn'
    simp [runFetched, previous, next, executePrefix_step s n hn']

theorem prefixFour_nonvolatile (s : Cpu) (live : s.ms = none) :
    nonvolatile (executePrefix 4 s) = nonvolatile s := by
  simp [nonvolatile, executePrefix, instructions, zeroExtend, selectBelow, compareCapacity, loadCount,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Value.zext, Size.mask, Cc.eval]

theorem prefixFour_ambient (s : Cpu) (live : s.ms = none) :
    ambient (executePrefix 4 s) = ambient s := by
  simp [ambient, executePrefix, instructions, zeroExtend, selectBelow, compareCapacity, loadCount,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Value.zext, Size.mask, Cc.eval, Flags.sub, Flags.fromResult]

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
  have four := prefix_before_store s e.running 4 (by decide)
  have value := prefixFour_reference s e.running
  have store := storeOutput_effect (executePrefix 4 s) four.1
  have fiveLive : (executePrefix 5 s).ms = none := by rw [prefix_five, store.2.2]
  have clear := clearStatus_effect (executePrefix 5 s) fiveLive
  have sixLive : (executePrefix 6 s).ms = none := by rw [prefix_six, clear.2.2]
  have stack := output_preserves_return s.mem s.regs.rsi s.regs.rsp (referenceValue s) e.outputStack
  have target : canonical ((executePrefix 6 s).mem.readSize .q (executePrefix 6 s).regs.rsp) = true := by
    rw [prefix_six, clear.2.1, clear.1, prefix_five, store.1, store.2.1,
      four.2.1, four.2.2.2.1, four.2.2.2.2.1, value, stack]
    exact e.canonicalReturn
  constructor
  · have ret := return_effect (executePrefix 6 s) sixLive target
    change nonvolatile (step returnInstruction (executePrefix 6 s)) = _
    unfold nonvolatile
    rw [ret.2.2.1, prefix_six, clear.1, prefix_five, store.2.1]
    exact prefixFour_nonvolatile s e.running
  · rw [call, prefix_seven, return_ambient _ sixLive target,
      prefix_six, clearStatus_ambient _ fiveLive,
      prefix_five, storeOutput_ambient _ four.1, prefixFour_ambient s e.running]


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

theorem modeledTrace_fixed (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp := by
  have one := prefix_before_store s e.running 1 (by decide)
  have two := prefix_before_store s e.running 2 (by decide)
  have three := prefix_before_store s e.running 3 (by decide)
  have four := prefix_before_store s e.running 4 (by decide)
  have five := prefix_late s e.running 5 (by decide)
  have six := prefix_late s e.running 6 (by decide)
  change [observe instructions[0]! (executePrefix 0 s),
    observe instructions[1]! (executePrefix 1 s),
    observe instructions[2]! (executePrefix 2 s),
    observe instructions[3]! (executePrefix 3 s),
    observe instructions[4]! (executePrefix 4 s),
    observe instructions[5]! (executePrefix 5 s),
    observe instructions[6]! (executePrefix 6 s)] = _
  have zero : executePrefix 0 s = s := rfl
  simp [expectedTrace, observe, instructions, loadCount, compareCapacity, selectBelow,
    zeroExtend, storeOutput, clearStatus, returnInstruction, zero,
    one.2.2.1, four.2.2.2.1, six.2.2.2.2.1, one.2.2.2.2.2, two.2.2.2.2.2,
    three.2.2.2.2.2, four.2.2.2.2.2, five.2.2.2.2.2, six.2.2.2.2.2, offsets,
    Ea.addr, Ea.offset, Cpu.getReg, Regs.get, e.ip, Size.bytes]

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
  exact writeOutput_frame s.mem s.regs.rsi address _ outside

theorem callGuarantee : CallGuarantee := by
  intro s base r w x e
  have h := call_effect s base r w x e
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, call_frames s base r w x e⟩

theorem sevenFetchedSteps : SevenFetchedSteps := by
  intro s base r w x e
  exact runFetched_prefix s base r w x e 7 (by decide)

theorem publicTrace : PublicTrace := by
  intro s t base r w x hs ht input output stack
  constructor
  · rw [modeledTrace_fixed s base r w x hs, modeledTrace_fixed t base r w x ht,
      input, output, stack]
  · simp [modeledTrace]

theorem traceCoverage : TraceCoverage := by
  intro s base r w x e
  exact ⟨modeledTrace_fixed s base r w x e, by simp [modeledTrace]⟩

theorem equal : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, sevenFetchedSteps, sevenFetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RingFree.X86_64

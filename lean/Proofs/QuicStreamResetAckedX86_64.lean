import Requirements.QuicStreamResetAckedX86_64Equal
import Std.Tactic.BVDecide

namespace Quic.StreamResetAcked.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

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

theorem clearStatus_ip (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).rip = s.rip + 2#64 := by
  simp [clearStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]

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

theorem markFlags_effect (s : Cpu) (live : s.ms = none) :
    (step markFlags s).mem = s.mem.writeSize .q s.regs.rdi (referenceValue s) ∧
    (step markFlags s).regs = s.regs ∧ (step markFlags s).ms = none ∧
    (step markFlags s).rip = s.rip + 4 ∧ ambient (step markFlags s) = ambient s := by
  simp [markFlags, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc,
    Value.writeView, Flags.logic, Flags.fromResult, Size.mask, ambient, referenceValue, Quic.StreamResetAcked.mark]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [full]

theorem prefixFacts (s : Cpu) (live : s.ms = none) (n : Nat) (hn : n = 1 ∨ n = 2) :
    let t := executePrefix n s
    t.ms = none ∧ t.mem = s.mem.writeSize .q s.regs.rdi (referenceValue s) ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
    t.rip = s.rip + BitVec.ofNat 64 offsets[n]! := by
  have h := markFlags_effect s live
  rcases hn with rfl | rfl
  · exact ⟨h.2.2.1, h.1, congrArg Regs.rdi h.2.1, congrArg Regs.rsp h.2.1, h.2.2.2.1⟩
  · change let t := step clearStatus (step markFlags s); _
    dsimp only
    have c := clearStatus_effect _ h.2.2.1
    have ip := clearStatus_ip _ h.2.2.1
    have p2 : executePrefix 2 s = step clearStatus (step markFlags s) := rfl
    simp [p2, c.1, c.2.1, c.2.2, h.1, h.2.1, h.2.2.2.1, ip, offsets, BitVec.add_assoc]

theorem returnReady (s : Cpu) (base : Val) (r w x : Val → Prop) (e : EqualEntry s base r w x) :
    let t := executePrefix 2 s
    canonical (t.mem.readSize .q t.regs.rsp) = true ∧
    t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  dsimp only
  have h := prefixFacts s e.running 2 (by omega)
  have hret : (executePrefix 2 s).mem.readSize .q (executePrefix 2 s).regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
    rw [h.2.1, h.2.2.2.1, output_preserves_return _ _ _ _ e.flagsStack]
  exact ⟨hret ▸ e.canonicalReturn, hret⟩

theorem callFacts (s : Cpu) (base : Val) (r w x : Val → Prop) (e : EqualEntry s base r w x) :
    (call s).mem = s.mem.writeSize .q s.regs.rdi (referenceValue s) ∧
    (call s).regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8} ∧
    (call s).rip = s.mem.readSize .q s.regs.rsp ∧
    (call s).ms = none ∧ ambient (call s) = ambient s := by
  have h := markFlags_effect s e.running
  have c := clearStatus_effect _ h.2.2.1
  have ca := clearStatus_ambient _ h.2.2.1
  have hs := prefixFacts s e.running 2 (by omega)
  have ready := returnReady s base r w x e
  have ret := return_effect _ hs.1 ready.1
  have ra := return_ambient _ hs.1 ready.1
  have shape : call s = step returnInstruction (executePrefix 2 s) := rfl
  have p2 : executePrefix 2 s = step clearStatus (step markFlags s) := rfl
  rw [shape, ret.1, ret.2.1, ret.2.2.1, ret.2.2.2, ra, ready.2, hs.2.1, p2, c.1, ca, h.2.1, h.2.2.2.2]
  simp

theorem fetch_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n < 3) :
    fetch base (executePrefix n s) = some (instructions[n]!) := by
  have facts : memoryImage base (executePrefix n s).mem = byteImage ∧
      (executePrefix n s).rip = base + BitVec.ofNat 64 offsets[n]! := by
    by_cases before : n = 0
    · subst n
      exact ⟨e.image, by simpa [executePrefix, offsets] using e.ip⟩
    · have f := prefixFacts s e.running n (by omega)
      rw [f.2.1, output_preserves_image _ _ _ _ e.flagsCode, e.image, f.2.2.2.2, e.ip]
      exact ⟨rfl, rfl⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have bound : offsets[n]! < 2 ^ 64 := by
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  rw [fetch_at _ base _ facts.1 facts.2 bound]
  rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem runFetched_prefix (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) (n : Nat) (hn : n ≤ 3) :
    runFetched base s n = some (executePrefix n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 3 := by omega
    have previous := ih (by omega)
    have next := fetch_prefix s base r w x e n hn'
    have stepEq : executePrefix (n + 1) s = step (instructions[n]!) (executePrefix n s) := by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> rfl
    simp [runFetched, previous, next, stepEq]

theorem modeledTrace_fixed (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : EqualEntry s base r w x) :
    modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsp := by
  have h1 := prefixFacts s e.running 1 (by omega)
  have h2 := prefixFacts s e.running 2 (by omega)
  change [observe markFlags s, observe clearStatus (executePrefix 1 s),
    observe returnInstruction (executePrefix 2 s)] = _
  simp [observe, markFlags, clearStatus, returnInstruction, expectedTrace, h1.2.2.2.2,
    h2.2.2.2.2, h2.2.2.2.1, e.ip, offsets, Ea.addr, Ea.offset, Regs.get, Size.bytes]

theorem statusGuarantee : StatusGuarantee := by
  intro s base r w x e
  have h := callFacts s base r w x e
  simp [h.2.1, h.2.2.2.1, Quic.StreamResetAcked.status]

theorem referenceGuarantee : ReferenceGuarantee := by
  intro s base r w x e
  rw [(callFacts s base r w x e).1, roundtrip_readSize_writeSize_q]

theorem priorIndependent : PriorIndependent := by
  intro s t bs bt r w x es et h
  rw [referenceGuarantee _ _ _ _ _ es, referenceGuarantee _ _ _ _ _ et, h]

theorem exactEffect : ExactEffect := by
  intro s base r w x e
  have h := callFacts s base r w x e
  exact ⟨h.1, h.2.2.2.2⟩

theorem accessAndFrame : AccessAndFrame := by
  intro s base r w x e
  refine ⟨modeledTrace_fixed _ _ _ _ _ e, ?_⟩
  intro address outside
  rw [(callFacts s base r w x e).1]
  exact writeOutput_frame _ _ _ _ outside

theorem callGuarantee : CallGuarantee := by
  intro s base r w x e
  have h := callFacts s base r w x e
  simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, nonvolatile, Quic.StreamResetAcked.status]

theorem fetchedSteps : FetchedSteps := by
  intro s base r w x e
  exact runFetched_prefix _ _ _ _ _ e 3 (by omega)

theorem publicTrace : PublicTrace := by
  intro s t base r w x es et hf hs
  rw [modeledTrace_fixed _ _ _ _ _ es, modeledTrace_fixed _ _ _ _ _ et, hf, hs]
  simp [expectedTrace]

theorem traceCoverage : TraceCoverage := by
  intro s base r w x e
  rw [modeledTrace_fixed _ _ _ _ _ e]
  exact ⟨rfl, rfl⟩

theorem equal : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, fetchedSteps, fetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.StreamResetAcked.X86_64

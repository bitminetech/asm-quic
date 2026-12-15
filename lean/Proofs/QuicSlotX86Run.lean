import Expected.QuicSlotX86Run
import Proofs.QuicSlotX86Fetch
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64

open X86
open Quic.Rd8.X86_64 (allOnes cleared clearRax ret output_preserves_return)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem maskedHandle (w : Word) : w &&& 4294967295#64 = BitVec.ofNat 64 (index w) := by
  apply BitVec.eq_of_toNat_eq
  have small : index w < 2^64 := Nat.lt_trans (show (w.setWidth 32).toNat < 2^32 from (w.setWidth 32).isLt) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change w.toNat &&& (2^32 - 1) = index w
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 32

private theorem d0 : instructionAt 0 = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ := rfl
private theorem d3 : instructionAt 3 = some ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ := rfl
private theorem d5 : instructionAt 5 = some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
private theorem d8 : instructionAt 8 = some ⟨.jcc .ae 27, 2⟩ := rfl
private theorem d10 : instructionAt 10 = some ⟨.imulr .q .rax (.mem {base := some .rdx}) none, 4⟩ := rfl
private theorem d14 : instructionAt 14 = some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ := rfl
private theorem d17 : instructionAt 17 = some ⟨.lea .q .r10 {base := some .r8, index := some .rax}, 4⟩ := rfl
private theorem d21 : instructionAt 21 = some ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩ := rfl
private theorem d25 : instructionAt 25 = some ⟨.bin .cmp .d (.mem {base := some .r10}) (.reg .rcx), 3⟩ := rfl
private theorem d28 : instructionAt 28 = some ⟨.jcc .ne 7, 2⟩ := rfl
private theorem d30 : instructionAt 30 = some ⟨.bin .cmp .d (.mem {base := some .r10, disp := 4}) (.imm 0), 5⟩ := rfl
private theorem d35 : instructionAt 35 = some ⟨.jcc .ne 2, 2⟩ := rfl
private theorem d37 : instructionAt 37 = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
private theorem d39 : instructionAt 39 = some ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩ := rfl
private theorem d44 : instructionAt 44 = some ⟨.ret, 1⟩ := rfl
private theorem d42 : instructionAt 42 = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

private theorem loadHandle (s : Cpu) (live : s.ms = none) :
    prefixStep s 0 = {s with regs := {s.regs with rcx := handle s}, rip := s.rip + 3} := by
  simp [prefixStep, d0, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, handle, allOnes]

private theorem loadIndex (s : Cpu) (live : s.ms = none) :
    prefixStep s 3 = {s with regs := {s.regs with rax := BitVec.ofNat 64 (index s.regs.rcx)}, rip := s.rip + 2} := by
  simp [prefixStep, d3, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
    Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]
  rw [maskedHandle]

private theorem cmpCount (s : Cpu) (live : s.ms = none) :
    prefixStep s 5 = {s with flags := Flags.sub .q s.regs.rax (count s) s.flags, rip := s.rip + 3} := by
  simp [prefixStep, d5, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, count, allOnes]

private theorem signedWord (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem mulWord (a b : Word) : (Value.imulPair .q a b).1 = a * b := by
  unfold Value.imulPair
  rw [signedWord, signedWord]
  let product := a.toInt * b.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = a * b
  have positive := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := positive) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bounded : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have lt := Int.emod_lt_of_pos product (by decide : 0 < (2 : Int) ^ 64)
    omega
  have cast : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bounded]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [cast, show product = a.toInt * b.toInt by rfl, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private def scaled (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax (stride s)
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * stride s},
    flags := Flags.mulFlags overflow sf zf af pf s.flags, rip := s.rip + 4}

private theorem scale (s : Cpu) (live : s.ms = none) : prefixStep s 10 = scaled s := by
  simp [prefixStep, d10, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, stride, mulWord,
    show (Size.q != Size.b) = true by decide]

private theorem addTable (s : Cpu) (live : s.ms = none) :
    prefixStep s 14 = {s with
      regs := {s.regs with rax := s.regs.rax + table s},
      flags := Flags.add .q s.regs.rax (table s) s.flags, rip := s.rip + 3} := by
  simp [prefixStep, d14, table, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem addState (s : Cpu) (live : s.ms = none) :
    prefixStep s 17 = {s with regs := {s.regs with r10 := s.regs.r8 + s.regs.rax}, rip := s.rip + 4} := by
  simp [prefixStep, d17, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView, Scale.toVal, BitVec.add_comm]

private def shifted (s : Cpu) : Cpu :=
  let result := s.regs.rcx >>> 32
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with rcx := result},
    flags := Flags.shiftFlags .shr .q s.regs.rcx result 32 cf ofl af s.flags, rip := s.rip + 4}

private theorem shift (s : Cpu) (live : s.ms = none) : prefixStep s 21 = shifted s := by
  simp [prefixStep, d21, shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set,
    Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, allOnes]

private theorem cmpGeneration (s : Cpu) (live : s.ms = none) :
    prefixStep s 25 = {s with
      flags := Flags.sub .d (s.mem.readSize .d s.regs.r10) (Value.trunc .d s.regs.rcx) s.flags,
      rip := s.rip + 3} := by
  simp [prefixStep, d25, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, Flags.sub, BitVec.and_assoc]

private theorem cmpUse (s : Cpu) (live : s.ms = none) :
    prefixStep s 30 = {s with
      flags := Flags.sub .d (s.mem.readSize .d (s.regs.r10 + 4)) 0 s.flags,
      rip := s.rip + 5} := by
  simp [prefixStep, d30, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, Flags.sub, BitVec.and_assoc]

private theorem zf (a b : Word) (flags : Flags) :
    (Flags.sub .d a b flags).zf = decide (a.setWidth 32 = b.setWidth 32) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask]
  rw [BitVec.and_assoc, BitVec.and_self, maskedHandle]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    BitVec.toNat_sub, BitVec.toNat_setWidth, index]
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem jumpInRange (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 29) = true) :
    prefixStep s 8 = {s with rip := s.rip + (if s.flags.cf then 2 else 29)} := by
  change canonical (s.rip + 29#64) = true at target
  simp [prefixStep, d8, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, BitVec.add_assoc, target]
  cases s.flags.cf <;> simp [target]

private theorem jumpGeneration (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9) = true) :
    prefixStep s 28 = {s with rip := s.rip + (if s.flags.zf then 2 else 9)} := by
  change canonical (s.rip + 9#64) = true at target
  simp [prefixStep, d28, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, BitVec.add_assoc, target]
  cases s.flags.zf <;> simp [target]

private theorem jumpUse (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 4) = true) :
    prefixStep s 35 = {s with rip := s.rip + (if s.flags.zf then 2 else 4)} := by
  change canonical (s.rip + 4#64) = true at target
  simp [prefixStep, d35, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, BitVec.add_assoc, target]
  cases s.flags.zf <;> simp [target]

private theorem storeOutput (s : Cpu) (live : s.ms = none) :
    prefixStep s 39 = {s with mem := s.mem.writeSize .q s.regs.r9 s.regs.rax, rip := s.rip + 3} := by
  simp [prefixStep, d39, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, allOnes]

private theorem retireStep {base : Word} {s t u : Cpu} {events : List Observation} {i : Instr}
    (n : Nat) (bounded : n < 45) (loaded : HasImage base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 n) (decoded : instructionAt n = some i)
    (next : prefixStep s n = t) (tail : Fetched base t events u) :
    Fetched base s (observe s i :: events) u := by
  apply retire n bounded loaded running pc decoded _ tail
  simpa [prefixStep, decoded] using next

def untouched (s : Cpu) := (s.flags.df, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

theorem runPreserving : ∀ base s, Entry base s →
    ∃ t, Fetched base s (expectedTrace base s) t ∧ untouched t = untouched s ∧ ReturnEffects s t := by
  intro base s e
  let low := BitVec.ofNat 64 (index (handle s))
  let s1 : Cpu := {s with regs := {s.regs with rcx := handle s}, rip := base + 3}
  let s2 : Cpu := {s1 with regs := {s1.regs with rax := low}, rip := base + 5}
  let s3 : Cpu := {s2 with flags := Flags.sub .q low (count s) s.flags, rip := base + 8}
  let s4 : Cpu := {s3 with rip := base + (if InRange s then 10 else 37)}
  let s5 := scaled s4
  let s6 : Cpu := {s5 with
    regs := {s5.regs with rax := slot s}
    flags := Flags.add .q s5.regs.rax (table s) s5.flags
    rip := base + 17}
  let s7 : Cpu := {s6 with regs := {s6.regs with r10 := candidateAddr s}, rip := base + 21}
  let s8 := shifted s7
  let s9 : Cpu := {s8 with
    flags := Flags.sub .d (s.mem.readSize .d (candidateAddr s)) (Value.trunc .d s8.regs.rcx) s8.flags
    rip := base + 28}
  let s10 : Cpu := {s9 with rip := base + (if Current s then 30 else 37)}
  let s11 : Cpu := {s10 with
    flags := Flags.sub .d (s.mem.readSize .d (candidateAddr s + 4)) 0 s10.flags
    rip := base + 35}
  let s12 : Cpu := {s11 with rip := base + (if Vacant s then 37 else 39)}
  let ready := if InRange s then
    if Current s then
      if Vacant s then cleared s12 else s12
    else cleared s10
  else cleared s4
  let stored : Cpu := {ready with mem := s.mem.writeSize .q s.regs.r9 (desired s), rip := base + 42}
  let returned := cleared stored
  let t : Cpu := {returned with
    regs := {returned.regs with rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp}
  have hs0 : prefixStep s 0 = s1 := by
    simpa [s1, e.pc] using loadHandle s e.running
  have hs3 : prefixStep s1 3 = s2 := by
    simpa [s2, s1, low, BitVec.add_assoc] using loadIndex s1 e.running
  have hs5 : prefixStep s2 5 = s3 := by
    simpa [s3, s2, s1, count, BitVec.add_assoc] using cmpCount s2 e.running
  have hs8 : prefixStep s3 8 = s4 := by
    rw [jumpInRange s3 e.running (by simpa [s3, BitVec.add_assoc] using e.rejectedTarget)]
    have lowNat : low.toNat = index (handle s) := by
      change (BitVec.ofNat 64 (index (handle s))).toNat = _
      have h : index (handle s) < 2^64 :=
        Nat.lt_trans (show ((handle s).setWidth 32).toNat < 2^32 from ((handle s).setWidth 32).isLt) (by decide)
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    change {s3 with rip := s3.rip + (if s3.flags.cf then 2 else 29)} = s4
    simp [s4, s3, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, allOnes, lowNat, InRange]
    split <;> simp_all [BitVec.add_assoc]
  have hs10 : prefixStep s4 10 = s5 := scale s4 e.running
  have hs14 (valid : InRange s) : prefixStep s5 14 = s6 := by
    rw [addTable s5 e.running]
    have sum : low * stride s + table s = slot s := by
      simp [low, slot, candidate, slotOffset, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]
    simp [s6, s5, scaled, s4, s3, s2, s1, table, stride, valid, BitVec.add_assoc, ← sum]
  have hs17 : prefixStep s6 17 = s7 := by
    simpa [s7, s6, s5, scaled, s4, s3, s2, s1, candidateAddr, BitVec.add_assoc] using addState s6 e.running
  have hs21 : prefixStep s7 21 = s8 := shift s7 e.running
  have hs25 : prefixStep s8 25 = s9 := by
    simpa [s9, s8, shifted, s7, s6, s5, scaled, s4, s3, s2, s1, BitVec.add_assoc] using cmpGeneration s8 e.running
  have hs28 : prefixStep s9 28 = s10 := by
    rw [jumpGeneration s9 e.running (by simpa [s9, BitVec.add_assoc] using e.rejectedTarget)]
    change {s9 with rip := s9.rip + (if s9.flags.zf then 2 else 9)} = s10
    have truncated (w : Word) : (Value.trunc .d w).setWidth 32 = w.setWidth 32 := by
      simp only [Value.trunc, Size.mask, BitVec.setWidth_and]
      exact BitVec.and_allOnes
    have flag : s9.flags.zf = decide (Current s) := by
      change (Flags.sub .d (s.mem.readSize .d (candidateAddr s)) (Value.trunc .d s8.regs.rcx)
        s8.flags).zf = _
      rw [zf, truncated]
      rfl
    rw [flag]
    by_cases same : Current s <;> simp [s10, s9, same, BitVec.add_assoc]
  have hs30 (same : Current s) : prefixStep s10 30 = s11 := by
    simpa [s11, s10, s9, s8, shifted, s7, s6, s5, scaled, s4, s3, s2, s1, same, BitVec.add_assoc]
      using cmpUse s10 e.running
  have hs35 : prefixStep s11 35 = s12 := by
    rw [jumpUse s11 e.running (by simpa [s11, BitVec.add_assoc] using e.acceptedTarget)]
    change {s11 with rip := s11.rip + (if s11.flags.zf then 2 else 4)} = s12
    simp [s12, s11, zf, Vacant, project, candidateAddr]
    split <;> simp_all [BitVec.add_assoc]
  have clear (u : Cpu) (live : u.ms = none) : prefixStep u 37 = cleared u := by
    simpa [prefixStep, d37] using clearRax u live
  have readyEffects : ready.rip = base + 39 ∧ ready.mem = s.mem ∧ ready.regs.r9 = s.regs.r9 ∧
      ready.regs.rsp = s.regs.rsp ∧ ready.ms = none ∧ ready.regs.rax = desired s := by
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (ready.regs.rax = (resolve _ _ _ _ _).getD 0)
    by_cases valid : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp [ready, cleared, returned, stored, s12, s11, s10, s9, s8, shifted, s7, s6, s5, scaled,
        s4, s3, s2, s1, Cpu.undefBit, e.running, BitVec.add_assoc, valid, same, empty, resolve,
        show (index (handle s) < (count s).toNat) = InRange s from rfl,
        show ((project s (slot s)).generation = generation (handle s)) = Current s from rfl,
        show ((project s (slot s)).inUse = 0) = Vacant s from rfl,
        show candidate (table s) (stride s) (handle s) = slot s from rfl] <;>
      simp_all [Vacant]
  have hs39 : prefixStep ready 39 = stored := by
    rw [storeOutput ready readyEffects.2.2.2.2.1]
    simp [stored, readyEffects.1, readyEffects.2.1, readyEffects.2.2.1, readyEffects.2.2.2.2.2, BitVec.add_assoc]
  have hs42 : prefixStep stored 42 = returned := by
    simpa [prefixStep, d42, returned] using clearRax stored readyEffects.2.2.2.2.1
  have stableReturn : returned.mem.readSize .q returned.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    change (s.mem.writeSize .q s.regs.r9 (desired s)).readSize .q ready.regs.rsp = _
    rw [readyEffects.2.2.2.1]
    exact output_preserves_return s.mem s.regs.r9 s.regs.rsp _ e.outputStack
  have hs44 : prefixStep returned 44 = t := by
    have live : returned.ms = none := readyEffects.2.2.2.2.1
    rw [prefixStep, d44]
    change step Quic.Rd8.X86_64.returnInstruction returned = t
    rw [ret returned live (by rw [stableReturn]; exact e.canonicalReturn), stableReturn]
    simp [t, returned, cleared, stored, Cpu.undefBit, readyEffects.2.2.2.1]
  have loaded := write_preserves_image base s.mem s.regs.r9 (desired s) e.loaded e.outputCode
  have tail := retireStep 39 (by decide) (readyEffects.2.1 ▸ e.loaded) readyEffects.2.2.2.2.1 readyEffects.1 d39 hs39
    (retireStep 42 (by decide) loaded readyEffects.2.2.2.2.1 rfl d42 hs42
      (retireStep 44 (by decide) loaded readyEffects.2.2.2.2.1 (by simp [returned, cleared, stored, Cpu.undefBit, BitVec.add_assoc]) d44 hs44 (.done t)))
  refine ⟨t, ?_, ?_, rfl, rfl, rfl, rfl, readyEffects.2.2.2.2.1, ?_⟩
  · by_cases inside : InRange s
    · by_cases same : Current s
      · by_cases empty : Vacant s
        · have suffix := tail
          have hr : ready = cleared s12 := by simp [ready, inside, same, empty]
          rw [hr] at suffix
          have p12 : s12.rip = base + 37 := by simp [s12, empty]
          have suffix := retireStep (s := s12) 37 (by decide) e.loaded e.running p12 d37 (clear s12 e.running) suffix
          have suffix := retireStep (s := s11) 35 (by decide) e.loaded e.running rfl d35 hs35 suffix
          have p10 : s10.rip = base + 30 := by simp [s10, same]
          have suffix := retireStep (s := s10) 30 (by decide) e.loaded e.running p10 d30 (hs30 same) suffix
          have suffix := retireStep (s := s9) 28 (by decide) e.loaded e.running rfl d28 hs28 suffix
          have suffix := retireStep (s := s8) 25 (by decide) e.loaded e.running (by simp [s8, shifted, s7, Cpu.undefBit, BitVec.add_assoc]) d25 hs25 suffix
          have suffix := retireStep (s := s7) 21 (by decide) e.loaded e.running rfl d21 hs21 suffix
          have suffix := retireStep (s := s6) 17 (by decide) e.loaded e.running rfl d17 hs17 suffix
          have p5 : s5.rip = base + 14 := by simp [s5, scaled, Cpu.undefBit, s4, inside, BitVec.add_assoc]
          have suffix := retireStep (s := s5) 14 (by decide) e.loaded e.running p5 d14 (hs14 inside) suffix
          have p4 : s4.rip = base + 10 := by simp [s4, inside]
          have suffix := retireStep (s := s4) 10 (by decide) e.loaded e.running p4 d10 hs10 suffix
          have suffix := retireStep (s := s3) 8 (by decide) e.loaded e.running rfl d8 hs8 suffix
          have suffix := retireStep (s := s2) 5 (by decide) e.loaded e.running rfl d5 hs5 suffix
          have suffix := retireStep (s := s1) 3 (by decide) e.loaded e.running rfl d3 hs3 suffix
          have suffix := retireStep (s := s) 0 (by decide) e.loaded e.running (by simpa using e.pc) d0 hs0 suffix
          simpa [expectedTrace, executionPath, expectedObservation, observe, hr, inside, same, empty,
            s1, s2, s3, s4, s5, scaled, s6, s7, s8, shifted, s9, s10, s11, s12, stored, returned,
            cleared, Cpu.undefBit, e.pc, Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc, Size.bytes] using suffix
        · have suffix := tail
          have hr : ready = s12 := by simp [ready, inside, same, empty]
          rw [hr] at suffix
          have suffix := retireStep (s := s11) 35 (by decide) e.loaded e.running rfl d35 hs35 suffix
          have p10 : s10.rip = base + 30 := by simp [s10, same]
          have suffix := retireStep (s := s10) 30 (by decide) e.loaded e.running p10 d30 (hs30 same) suffix
          have suffix := retireStep (s := s9) 28 (by decide) e.loaded e.running rfl d28 hs28 suffix
          have suffix := retireStep (s := s8) 25 (by decide) e.loaded e.running (by simp [s8, shifted, s7, Cpu.undefBit, BitVec.add_assoc]) d25 hs25 suffix
          have suffix := retireStep (s := s7) 21 (by decide) e.loaded e.running rfl d21 hs21 suffix
          have suffix := retireStep (s := s6) 17 (by decide) e.loaded e.running rfl d17 hs17 suffix
          have p5 : s5.rip = base + 14 := by simp [s5, scaled, Cpu.undefBit, s4, inside, BitVec.add_assoc]
          have suffix := retireStep (s := s5) 14 (by decide) e.loaded e.running p5 d14 (hs14 inside) suffix
          have p4 : s4.rip = base + 10 := by simp [s4, inside]
          have suffix := retireStep (s := s4) 10 (by decide) e.loaded e.running p4 d10 hs10 suffix
          have suffix := retireStep (s := s3) 8 (by decide) e.loaded e.running rfl d8 hs8 suffix
          have suffix := retireStep (s := s2) 5 (by decide) e.loaded e.running rfl d5 hs5 suffix
          have suffix := retireStep (s := s1) 3 (by decide) e.loaded e.running rfl d3 hs3 suffix
          have suffix := retireStep (s := s) 0 (by decide) e.loaded e.running (by simpa using e.pc) d0 hs0 suffix
          simpa [expectedTrace, executionPath, expectedObservation, observe, hr, inside, same, empty,
            s1, s2, s3, s4, s5, scaled, s6, s7, s8, shifted, s9, s10, s11, s12, stored, returned,
            cleared, Cpu.undefBit, e.pc, Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc, Size.bytes] using suffix
      · have suffix := tail
        have hr : ready = cleared s10 := by simp [ready, inside, same]
        rw [hr] at suffix
        have p10 : s10.rip = base + 37 := by simp [s10, same]
        have suffix := retireStep (s := s10) 37 (by decide) e.loaded e.running p10 d37 (clear s10 e.running) suffix
        have suffix := retireStep (s := s9) 28 (by decide) e.loaded e.running rfl d28 hs28 suffix
        have suffix := retireStep (s := s8) 25 (by decide) e.loaded e.running (by simp [s8, shifted, s7, Cpu.undefBit, BitVec.add_assoc]) d25 hs25 suffix
        have suffix := retireStep (s := s7) 21 (by decide) e.loaded e.running rfl d21 hs21 suffix
        have suffix := retireStep (s := s6) 17 (by decide) e.loaded e.running rfl d17 hs17 suffix
        have p5 : s5.rip = base + 14 := by simp [s5, scaled, Cpu.undefBit, s4, inside, BitVec.add_assoc]
        have suffix := retireStep (s := s5) 14 (by decide) e.loaded e.running p5 d14 (hs14 inside) suffix
        have p4 : s4.rip = base + 10 := by simp [s4, inside]
        have suffix := retireStep (s := s4) 10 (by decide) e.loaded e.running p4 d10 hs10 suffix
        have suffix := retireStep (s := s3) 8 (by decide) e.loaded e.running rfl d8 hs8 suffix
        have suffix := retireStep (s := s2) 5 (by decide) e.loaded e.running rfl d5 hs5 suffix
        have suffix := retireStep (s := s1) 3 (by decide) e.loaded e.running rfl d3 hs3 suffix
        have suffix := retireStep (s := s) 0 (by decide) e.loaded e.running (by simpa using e.pc) d0 hs0 suffix
        simpa [expectedTrace, executionPath, expectedObservation, observe, hr, inside, same,
          s1, s2, s3, s4, s5, scaled, s6, s7, s8, shifted, s9, s10, stored, returned,
          cleared, Cpu.undefBit, e.pc, Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc, Size.bytes] using suffix
    · have suffix := tail
      have hr : ready = cleared s4 := by simp [ready, inside]
      rw [hr] at suffix
      have p4 : s4.rip = base + 37 := by simp [s4, inside]
      have suffix := retireStep (s := s4) 37 (by decide) e.loaded e.running p4 d37 (clear s4 e.running) suffix
      have suffix := retireStep (s := s3) 8 (by decide) e.loaded e.running rfl d8 hs8 suffix
      have suffix := retireStep (s := s2) 5 (by decide) e.loaded e.running rfl d5 hs5 suffix
      have suffix := retireStep (s := s1) 3 (by decide) e.loaded e.running rfl d3 hs3 suffix
      have suffix := retireStep (s := s) 0 (by decide) e.loaded e.running (by simpa using e.pc) d0 hs0 suffix
      simpa [expectedTrace, executionPath, expectedObservation, observe, hr, inside,
        s1, s2, s3, s4, stored, returned, cleared, Cpu.undefBit, e.pc, Ea.addr, Ea.offset,
        Regs.get, BitVec.add_assoc, Size.bytes] using suffix
  · by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      simp only [t,returned,stored,ready,inside,same,empty,↓reduceIte] <;> rfl
  · intro r hr0 hr1 hr2 hr3
    by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
      cases r <;> simp_all [t, returned, stored, ready, cleared, s12, s11, s10, s9, s8, shifted,
        s7, s6, s5, scaled, s4, s3, s2, s1, Cpu.undefBit, Regs.get]

theorem run : RunExpected := by
  intro base s e
  obtain ⟨t,r,_,post⟩ := runPreserving base s e
  exact ⟨t,r,post⟩

theorem fetched_unique {base : Word} {s a b : Cpu} {left right : List Observation}
    (ha : Fetched base s left a) (hb : Fetched base s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

theorem complete : CompleteExpected := by
  intro base s admitted
  obtain ⟨result, fetched, effects⟩ := run base s admitted
  have len : (expectedTrace base s).length = (executionPath s).length := List.length_map _
  refine ⟨⟨result, len, fetched⟩, ?_⟩
  intro trace t actual
  obtain ⟨rfl, rfl⟩ := fetched_unique fetched actual.2 (len.trans actual.1.symm)
  exact ⟨rfl, effects⟩

end Quic.Slot.X86_64

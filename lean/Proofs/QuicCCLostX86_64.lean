import Std.Tactic.BVDecide
import Requirements.QuicCCLostX86_64
import Proofs.QuicCCLostReference

namespace Quic.CCLost.X86_64

open X86

set_option linter.unusedSimpArgs false

theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem fetchedAt {base : Word} {s t u : Cpu} {trace : List TraceEvent} {i : Instr}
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

theorem loadWord (s : Cpu) (b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some b, disp := disp}), n⟩ s =
      { s with
        regs := {s.regs with rax := s.mem.readSize .q (s.regs.get b + (↑disp : Word))}
        rip := s.rip + BitVec.ofNat 64 n } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes]
  try rfl

theorem storeWord (s : Cpu) (disp : Int) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := disp}) (.reg .rax), 7⟩ s =
      { s with
        mem := s.mem.writeSize .q (s.regs.rdi + (↑disp : Word)) s.regs.rax
        rip := s.rip + 7 } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem cmpRecovery (s : Cpu) (live : s.ms = none) :
    step checkRecovery s =
      { s with
        flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (conn s + recoveryOffset)) s.flags
        rip := s.rip + 7 } := by
  simp [checkRecovery, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allOnes, conn, recoveryOffset]

theorem cmpMinimum (s : Cpu) (live : s.ms = none) :
    step checkMinimum s =
      { s with flags := Flags.sub .q s.regs.rax 2400 s.flags, rip := s.rip + 6 } := by
  simp [checkMinimum, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Size.mask, allOnes]

theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Word) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

theorem zero (a b : BitVec 64) (f : Flags) :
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

theorem branchEpoch (s : Cpu) (a b : Word) (f : Flags) (live : s.ms = none)
    (flags : s.flags = Flags.sub .q a b f) (target : canonical (s.rip + 2 + 47) = true) :
    step skipEpoch s = { s with rip := if b.toNat < a.toNat then s.rip + 2 else s.rip + 2 + 47 } := by
  change canonical (s.rip + 2#64 + 47#64) = true at target
  unfold skipEpoch
  simp only [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target, if_true, Bool.false_eq_true, if_false]
  simp only [Cc.eval, flags, carry, zero]
  by_cases h : b.toNat < a.toNat
  · have ne : a ≠ b := by intro eq; subst b; omega
    simp [h, ne, Nat.not_lt_of_gt h, Cpu.setRip, flags, live, target ]
  · by_cases e : a = b
    · simp [e, Cpu.setRip, flags, live, target]
    · have lt : a.toNat < b.toNat := by
        have ne : a.toNat ≠ b.toNat := fun he => e (BitVec.eq_of_toNat_eq he)
        omega
      simp [h, e, lt, Cpu.setRip, flags, live, target]

theorem branchClamp (s : Cpu) (a : Word) (f : Flags) (live : s.ms = none)
    (flags : s.flags = Flags.sub .q a 2400 f) (target : canonical (s.rip + 2 + 5) = true) :
    step skipClamp s =
      { s with rip := if a.toNat < 2400 then s.rip + 2 else s.rip + 2 + 5 } := by
  change canonical (s.rip + 2#64 + 5#64) = true at target
  unfold skipClamp
  simp only [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target, if_true, Bool.false_eq_true, if_false]
  simp only [Cc.eval, flags, carry]
  by_cases h : a.toNat < 2400 <;> simp [h, Cpu.setRip, flags, live, target]

def shifted (s : Cpu) (w : Word) : Cpu :=
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  { s with
    regs := {s.regs with rax := w >>> 1}
    flags := Flags.shiftFlags .shr .q w (w >>> 1) 1 cf ofl af s.flags
    rip := s.rip + 3 }

theorem shiftWord (s : Cpu) (live : s.ms = none) : step halveWindow s = shifted s s.regs.rax := by
  simp [halveWindow, shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Regs.get,
    Flags.shiftCount, Value.trunc, Size.mask, Value.writeView, allOnes]

theorem movMinimum (s : Cpu) (live : s.ms = none) :
    step clampWindow s = { s with regs := {s.regs with rax := 2400}, rip := s.rip + 5 } := by
  simp [clampWindow, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set,
    Value.trunc, Value.writeView, Size.mask]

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

theorem offsetApart (root other : Word) (offset : Nat) (bound : offset + 8 ≤ connectionSize)
    (apart : Apart root connectionSize other size) :
    Apart other size (root + BitVec.ofNat 64 offset) 8 := by
  intro i hi j hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact apart (offset + j) (by omega) i hi eq.symm

theorem fieldApart (root : BitVec 64) (a b : Nat)
    (ordered : a + 8 ≤ b) (bound : b + 8 ≤ 0x9d8) :
    Apart (root + BitVec.ofNat 64 a) 8 (root + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg (· - root) same
  dsimp only at eq
  rw [BitVec.add_comm root, BitVec.add_sub_cancel,
    BitVec.add_comm root, BitVec.add_sub_cancel] at eq
  have nat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at nat
  omega

set_option maxRecDepth 1024 in
set_option maxHeartbeats 350000 in
theorem replayNoReaction (base : Word) (s : Cpu) (e : Entry base s)
    (epoch : ¬ newEpoch (before s) (sent s)) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ 14 := by
  have branch1 : ¬ ((before s).recovery.toNat < (sent s).toNat) := epoch
  let s1 : Cpu := { s with regs := {s.regs with rax := sent s}, rip := s.rip + 3 }
  let s2 : Cpu := { s1 with flags := Flags.sub .q (sent s) (before s).recovery s.flags, rip := s1.rip + 7 }
  let s3 : Cpu := { s2 with rip := s2.rip + 2 + 47 }
  let s4 : Cpu := cleared s3
  let s5 : Cpu := { s4 with regs := {s4.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp }
  have target1 : canonical (s2.rip + 2 + 47) = true := by
    have destination : s2.rip + 2 + 47 = relativeAddress base 59 := by
      simp [s2, s1, e.pc, relativeAddress, BitVec.add_assoc]
    rw [destination]
    exact e.canonicalCode 59 (by decide)
  refine ⟨s5, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_neg, List.cons_append, List.nil_append]
    have h0 : step loadSent s = s1 := by
      have h := loadWord s .rsi 0 3 e.running
      simpa only [loadSent, s1, sent, sentPtr, Regs.get,
        show ((0 : Int) : Word) = 0#64 from rfl, BitVec.add_zero] using h
    have pc0 : s.rip = relativeAddress base 0 := by
      simp [relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at0 {trace : List TraceEvent} (tail : Fetched base s1 trace s5) :=
      fetchedAt (i := loadSent) (s := s) 0 e.image (show s.ms = none from e.running) pc0 (by decide +kernel) h0 tail
    have h1 : step checkRecovery s1 = s2 := by
      have h := cmpRecovery s1 e.running
      exact h
    have pc1 : s1.rip = relativeAddress base 3 := by
      simp [s1, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at1 {trace : List TraceEvent} (tail : Fetched base s2 trace s5) :=
      fetchedAt (i := checkRecovery) (s := s1) 3 e.image (show s1.ms = none from e.running) pc1 (by decide +kernel) h1 tail
    have h2 : step skipEpoch s2 = s3 := by
      have h := branchEpoch s2 (sent s) (before s).recovery s.flags e.running rfl target1
      rw [h, if_neg branch1]
    have pc2 : s2.rip = relativeAddress base 10 := by
      simp [s1, s2, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at2 {trace : List TraceEvent} (tail : Fetched base s3 trace s5) :=
      fetchedAt (i := skipEpoch) (s := s2) 10 e.image (show s2.ms = none from e.running) pc2 (by decide +kernel) h2 tail
    have h3 : step clearStatus s3 = s4 := by
      have h := clearRax s3 e.running
      exact h
    have pc3 : s3.rip = relativeAddress base 59 := by
      simp [s1, s2, s3, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at3 {trace : List TraceEvent} (tail : Fetched base s4 trace s5) :=
      fetchedAt (i := clearStatus) (s := s3) 59 e.image (show s3.ms = none from e.running) pc3 (by decide +kernel) h3 tail
    have h4 : step returnInstruction s4 = s5 := by
      have h := ret s4 e.running (by exact e.returnAddress)
      rw [h]
      rfl
    have pc4 : s4.rip = relativeAddress base 61 := by
      simp [s1, s2, s3, s4, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at4 {trace : List TraceEvent} (tail : Fetched base s5 trace s5) :=
      fetchedAt (i := returnInstruction) (s := s4) 61 e.image (show s4.ms = none from e.running) pc4 (by decide +kernel) h4 tail
    have replay := at0 (at1 (at2 (at3 (at4 (Fetched.done s5)))))
    simpa [s1, s2, s3, s4, s5, loadSent, checkRecovery, skipEpoch, clearStatus, returnInstruction, observe, relativeAddress, Ea.addr, Ea.offset, Regs.get,
      e.pc, BitVec.add_assoc, conn, sentPtr, nowPtr, recoveryOffset, thresholdOffset, windowOffset,
      shifted, cleared, Cpu.undefBit] using replay
  · simp [referenceMemory, epoch, s1, s2, s3, s4, s5, cleared, Cpu.undefBit]
  · simp [s1, s2, s3, s4, s5, NormalReturn, ambient, status, shifted, cleared, Cpu.undefBit, Flags.sub, Flags.fromResult, Flags.logic, e.running] <;> rfl
  · simp [expectedTrace, epoch]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 350000 in
theorem replayAboveFloor (base : Word) (s : Cpu) (e : Entry base s)
    (epoch : newEpoch (before s) (sent s))
    (small : ¬ ((before s).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ 14 := by
  have branch1 : ((before s).recovery.toNat < (sent s).toNat) := epoch
  let half := (before s).window >>> 1
  have halfNat : half.toNat = (before s).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have branch2 : ¬ (half.toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  have branch2Nat : ¬ (((before s).window >>> 1).toNat < 2400) := branch2
  let mR := s.mem.writeSize .q (conn s + recoveryOffset) (now s)
  let mT := mR.writeSize .q (conn s + thresholdOffset) half
  let mW := mT.writeSize .q (conn s + windowOffset) half
  have winStable : mR.readSize .q (conn s + windowOffset) = (before s).window :=
    output_preserves_return s.mem (conn s + recoveryOffset) (conn s + windowOffset) (now s)
      (fun i j hi hj => fieldApart (conn s) 0x8b8 0x8c8 (by decide) (by decide) i hi j hj)
  have retR := output_preserves_return s.mem (conn s + recoveryOffset) s.regs.rsp (now s)
    (fun i j hi hj => offsetApart _ _ 0x8c8 (by decide) e.separateRet i hi j hj)
  have retT := output_preserves_return mR (conn s + thresholdOffset) s.regs.rsp half
    (fun i j hi hj => offsetApart _ _ 0x8c0 (by decide) e.separateRet i hi j hj)
  have retW := output_preserves_return mT (conn s + windowOffset) s.regs.rsp half
    (fun i j hi hj => offsetApart _ _ 0x8b8 (by decide) e.separateRet i hi j hj)
  have retStable : mW.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    retW.trans (retT.trans retR)
  have imageR : memoryImage base mR = bytes :=
    stableImage base _ _ _ e.image (offsetApart _ _ 0x8c8 (by decide) e.separateCode)
  have imageT : memoryImage base mT = bytes :=
    stableImage base _ _ _ imageR (offsetApart _ _ 0x8c0 (by decide) e.separateCode)
  have imageW : memoryImage base mW = bytes :=
    stableImage base _ _ _ imageT (offsetApart _ _ 0x8b8 (by decide) e.separateCode)
  let s1 : Cpu := { s with regs := {s.regs with rax := sent s}, rip := s.rip + 3 }
  let s2 : Cpu := { s1 with flags := Flags.sub .q (sent s) (before s).recovery s.flags, rip := s1.rip + 7 }
  let s3 : Cpu := { s2 with rip := s2.rip + 2 }
  let s4 : Cpu := { s3 with regs := {s3.regs with rax := now s}, rip := s3.rip + 3 }
  let s5 : Cpu := { s4 with mem := mR, rip := s4.rip + 7 }
  let s6 : Cpu := { s5 with regs := {s5.regs with rax := (before s).window}, rip := s5.rip + 7 }
  let s7 : Cpu := shifted s6 (before s).window
  let s8 : Cpu := { s7 with mem := mT, rip := s7.rip + 7 }
  let s9 : Cpu := { s8 with flags := Flags.sub .q half 2400 s8.flags, rip := s8.rip + 6 }
  let s10 : Cpu := { s9 with rip := s9.rip + 2 + 5 }
  let s11 : Cpu := { s10 with mem := mW, rip := s10.rip + 7 }
  let s12 : Cpu := cleared s11
  let s13 : Cpu := { s12 with regs := {s12.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp }
  have target1 : canonical (s2.rip + 2 + 47) = true := by
    have destination : s2.rip + 2 + 47 = relativeAddress base 59 := by
      simp [s2, s1, e.pc, relativeAddress, BitVec.add_assoc]
    rw [destination]
    exact e.canonicalCode 59 (by decide)
  have target2 : canonical (s9.rip + 2 + 5) = true := by
    have destination : s9.rip + 2 + 5 = relativeAddress base 52 := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, e.pc, relativeAddress, BitVec.add_assoc, shifted, Cpu.undefBit]
    rw [destination]
    exact e.canonicalCode 52 (by decide)
  refine ⟨s13, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_pos, if_neg, small, List.cons_append, List.nil_append]
    have h0 : step loadSent s = s1 := by
      have h := loadWord s .rsi 0 3 e.running
      simpa only [loadSent, s1, sent, sentPtr, Regs.get,
        show ((0 : Int) : Word) = 0#64 from rfl, BitVec.add_zero] using h
    have pc0 : s.rip = relativeAddress base 0 := by
      simp [relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at0 {trace : List TraceEvent} (tail : Fetched base s1 trace s13) :=
      fetchedAt (i := loadSent) (s := s) 0 e.image (show s.ms = none from e.running) pc0 (by decide +kernel) h0 tail
    have h1 : step checkRecovery s1 = s2 := by
      have h := cmpRecovery s1 e.running
      exact h
    have pc1 : s1.rip = relativeAddress base 3 := by
      simp [s1, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at1 {trace : List TraceEvent} (tail : Fetched base s2 trace s13) :=
      fetchedAt (i := checkRecovery) (s := s1) 3 e.image (show s1.ms = none from e.running) pc1 (by decide +kernel) h1 tail
    have h2 : step skipEpoch s2 = s3 := by
      have h := branchEpoch s2 (sent s) (before s).recovery s.flags e.running rfl target1
      rw [h, if_pos branch1]
    have pc2 : s2.rip = relativeAddress base 10 := by
      simp [s1, s2, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at2 {trace : List TraceEvent} (tail : Fetched base s3 trace s13) :=
      fetchedAt (i := skipEpoch) (s := s2) 10 e.image (show s2.ms = none from e.running) pc2 (by decide +kernel) h2 tail
    have h3 : step loadNow s3 = s4 := by
      have h := loadWord s3 .rdx 0 3 e.running
      simpa only [loadNow, s4, now, nowPtr, Regs.get,
        show ((0 : Int) : Word) = 0#64 from rfl, BitVec.add_zero] using h
    have pc3 : s3.rip = relativeAddress base 12 := by
      simp [s1, s2, s3, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at3 {trace : List TraceEvent} (tail : Fetched base s4 trace s13) :=
      fetchedAt (i := loadNow) (s := s3) 12 e.image (show s3.ms = none from e.running) pc3 (by decide +kernel) h3 tail
    have h4 : step saveRecovery s4 = s5 := by
      have h := storeWord s4 0x8c8 e.running
      exact h
    have pc4 : s4.rip = relativeAddress base 15 := by
      simp [s1, s2, s3, s4, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at4 {trace : List TraceEvent} (tail : Fetched base s5 trace s13) :=
      fetchedAt (i := saveRecovery) (s := s4) 15 e.image (show s4.ms = none from e.running) pc4 (by decide +kernel) h4 tail
    have h5 : step loadWindow s5 = s6 := by
      have h := loadWord s5 .rdi 0x8b8 7 e.running
      change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x8b8}), 7⟩ s5 = s6
      erw [h]
      change { s5 with regs := {s5.regs with rax := mR.readSize .q (conn s + windowOffset)}, rip := s5.rip + 7 } = s6
      rw [winStable]
    have pc5 : s5.rip = relativeAddress base 22 := by
      simp [s1, s2, s3, s4, s5, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at5 {trace : List TraceEvent} (tail : Fetched base s6 trace s13) :=
      fetchedAt (i := loadWindow) (s := s5) 22 imageR (show s5.ms = none from e.running) pc5 (by decide +kernel) h5 tail
    have h6 : step halveWindow s6 = s7 := by
      have h := shiftWord s6 e.running
      exact h
    have pc6 : s6.rip = relativeAddress base 29 := by
      simp [s1, s2, s3, s4, s5, s6, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at6 {trace : List TraceEvent} (tail : Fetched base s7 trace s13) :=
      fetchedAt (i := halveWindow) (s := s6) 29 imageR (show s6.ms = none from e.running) pc6 (by decide +kernel) h6 tail
    have h7 : step saveThreshold s7 = s8 := by
      have h := storeWord s7 0x8c0 e.running
      exact h
    have pc7 : s7.rip = relativeAddress base 32 := by
      simp [s1, s2, s3, s4, s5, s6, s7, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at7 {trace : List TraceEvent} (tail : Fetched base s8 trace s13) :=
      fetchedAt (i := saveThreshold) (s := s7) 32 imageR (show s7.ms = none from e.running) pc7 (by decide +kernel) h7 tail
    have h8 : step checkMinimum s8 = s9 := by
      have h := cmpMinimum s8 e.running
      exact h
    have pc8 : s8.rip = relativeAddress base 39 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at8 {trace : List TraceEvent} (tail : Fetched base s9 trace s13) :=
      fetchedAt (i := checkMinimum) (s := s8) 39 imageT (show s8.ms = none from e.running) pc8 (by decide +kernel) h8 tail
    have h9 : step skipClamp s9 = s10 := by
      have h := branchClamp s9 half s8.flags e.running rfl target2
      rw [h, if_neg branch2]
    have pc9 : s9.rip = relativeAddress base 45 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at9 {trace : List TraceEvent} (tail : Fetched base s10 trace s13) :=
      fetchedAt (i := skipClamp) (s := s9) 45 imageT (show s9.ms = none from e.running) pc9 (by decide +kernel) h9 tail
    have h10 : step saveWindow s10 = s11 := by
      have h := storeWord s10 0x8b8 e.running
      exact h
    have pc10 : s10.rip = relativeAddress base 52 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at10 {trace : List TraceEvent} (tail : Fetched base s11 trace s13) :=
      fetchedAt (i := saveWindow) (s := s10) 52 imageT (show s10.ms = none from e.running) pc10 (by decide +kernel) h10 tail
    have h11 : step clearStatus s11 = s12 := by
      have h := clearRax s11 e.running
      exact h
    have pc11 : s11.rip = relativeAddress base 59 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at11 {trace : List TraceEvent} (tail : Fetched base s12 trace s13) :=
      fetchedAt (i := clearStatus) (s := s11) 59 imageW (show s11.ms = none from e.running) pc11 (by decide +kernel) h11 tail
    have h12 : step returnInstruction s12 = s13 := by
      have h := ret s12 e.running (by change canonical (mW.readSize .q s.regs.rsp) = true; rw [retStable]; exact e.returnAddress)
      rw [h]; change {s12 with regs := {s12.regs with rsp := s.regs.rsp + 8}, rip := mW.readSize .q s.regs.rsp} = s13; rw [retStable]
    have pc12 : s12.rip = relativeAddress base 61 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at12 {trace : List TraceEvent} (tail : Fetched base s13 trace s13) :=
      fetchedAt (i := returnInstruction) (s := s12) 61 imageW (show s12.ms = none from e.running) pc12 (by decide +kernel) h12 tail
    have replay := at0 (at1 (at2 (at3 (at4 (at5 (at6 (at7 (at8 (at9 (at10 (at11 (at12 (Fetched.done s13)))))))))))))
    simpa [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, loadSent, checkRecovery, skipEpoch, loadNow, saveRecovery, loadWindow, halveWindow, saveThreshold, checkMinimum, skipClamp, saveWindow, clearStatus, returnInstruction, observe, relativeAddress, Ea.addr, Ea.offset, Regs.get,
      e.pc, BitVec.add_assoc, conn, sentPtr, nowPtr, recoveryOffset, thresholdOffset, windowOffset,
      shifted, cleared, Cpu.undefBit] using replay
  · change mW = referenceMemory s
    simp only [referenceMemory, epoch, if_pos, if_neg, transition, halfWord, floorWord, branch2Nat]
    rfl
  · simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, NormalReturn, ambient, status, shifted, cleared, Cpu.undefBit, Flags.sub, Flags.fromResult, Flags.logic, e.running] <;> rfl
  · simp [expectedTrace, epoch, small]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 350000 in
theorem replayBelowFloor (base : Word) (s : Cpu) (e : Entry base s)
    (epoch : newEpoch (before s) (sent s))
    (small : ((before s).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ 14 := by
  have branch1 : ((before s).recovery.toNat < (sent s).toNat) := epoch
  let half := (before s).window >>> 1
  have halfNat : half.toNat = (before s).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have branch2 : (half.toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  have branch2Nat : (((before s).window >>> 1).toNat < 2400) := branch2
  let mR := s.mem.writeSize .q (conn s + recoveryOffset) (now s)
  let mT := mR.writeSize .q (conn s + thresholdOffset) half
  let mW := mT.writeSize .q (conn s + windowOffset) 2400
  have winStable : mR.readSize .q (conn s + windowOffset) = (before s).window :=
    output_preserves_return s.mem (conn s + recoveryOffset) (conn s + windowOffset) (now s)
      (fun i j hi hj => fieldApart (conn s) 0x8b8 0x8c8 (by decide) (by decide) i hi j hj)
  have retR := output_preserves_return s.mem (conn s + recoveryOffset) s.regs.rsp (now s)
    (fun i j hi hj => offsetApart _ _ 0x8c8 (by decide) e.separateRet i hi j hj)
  have retT := output_preserves_return mR (conn s + thresholdOffset) s.regs.rsp half
    (fun i j hi hj => offsetApart _ _ 0x8c0 (by decide) e.separateRet i hi j hj)
  have retW := output_preserves_return mT (conn s + windowOffset) s.regs.rsp 2400
    (fun i j hi hj => offsetApart _ _ 0x8b8 (by decide) e.separateRet i hi j hj)
  have retStable : mW.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    retW.trans (retT.trans retR)
  have imageR : memoryImage base mR = bytes :=
    stableImage base _ _ _ e.image (offsetApart _ _ 0x8c8 (by decide) e.separateCode)
  have imageT : memoryImage base mT = bytes :=
    stableImage base _ _ _ imageR (offsetApart _ _ 0x8c0 (by decide) e.separateCode)
  have imageW : memoryImage base mW = bytes :=
    stableImage base _ _ _ imageT (offsetApart _ _ 0x8b8 (by decide) e.separateCode)
  let s1 : Cpu := { s with regs := {s.regs with rax := sent s}, rip := s.rip + 3 }
  let s2 : Cpu := { s1 with flags := Flags.sub .q (sent s) (before s).recovery s.flags, rip := s1.rip + 7 }
  let s3 : Cpu := { s2 with rip := s2.rip + 2 }
  let s4 : Cpu := { s3 with regs := {s3.regs with rax := now s}, rip := s3.rip + 3 }
  let s5 : Cpu := { s4 with mem := mR, rip := s4.rip + 7 }
  let s6 : Cpu := { s5 with regs := {s5.regs with rax := (before s).window}, rip := s5.rip + 7 }
  let s7 : Cpu := shifted s6 (before s).window
  let s8 : Cpu := { s7 with mem := mT, rip := s7.rip + 7 }
  let s9 : Cpu := { s8 with flags := Flags.sub .q half 2400 s8.flags, rip := s8.rip + 6 }
  let s10 : Cpu := { s9 with rip := s9.rip + 2 }
  let s11 : Cpu := { s10 with regs := {s10.regs with rax := 2400}, rip := s10.rip + 5 }
  let s12 : Cpu := { s11 with mem := mW, rip := s11.rip + 7 }
  let s13 : Cpu := cleared s12
  let s14 : Cpu := { s13 with regs := {s13.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp }
  have target1 : canonical (s2.rip + 2 + 47) = true := by
    have destination : s2.rip + 2 + 47 = relativeAddress base 59 := by
      simp [s2, s1, e.pc, relativeAddress, BitVec.add_assoc]
    rw [destination]
    exact e.canonicalCode 59 (by decide)
  have target2 : canonical (s9.rip + 2 + 5) = true := by
    have destination : s9.rip + 2 + 5 = relativeAddress base 52 := by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, e.pc, relativeAddress, BitVec.add_assoc, shifted, Cpu.undefBit]
    rw [destination]
    exact e.canonicalCode 52 (by decide)
  refine ⟨s14, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_pos, if_neg, small, List.cons_append, List.nil_append]
    have h0 : step loadSent s = s1 := by
      have h := loadWord s .rsi 0 3 e.running
      simpa only [loadSent, s1, sent, sentPtr, Regs.get,
        show ((0 : Int) : Word) = 0#64 from rfl, BitVec.add_zero] using h
    have pc0 : s.rip = relativeAddress base 0 := by
      simp [relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at0 {trace : List TraceEvent} (tail : Fetched base s1 trace s14) :=
      fetchedAt (i := loadSent) (s := s) 0 e.image (show s.ms = none from e.running) pc0 (by decide +kernel) h0 tail
    have h1 : step checkRecovery s1 = s2 := by
      have h := cmpRecovery s1 e.running
      exact h
    have pc1 : s1.rip = relativeAddress base 3 := by
      simp [s1, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at1 {trace : List TraceEvent} (tail : Fetched base s2 trace s14) :=
      fetchedAt (i := checkRecovery) (s := s1) 3 e.image (show s1.ms = none from e.running) pc1 (by decide +kernel) h1 tail
    have h2 : step skipEpoch s2 = s3 := by
      have h := branchEpoch s2 (sent s) (before s).recovery s.flags e.running rfl target1
      rw [h, if_pos branch1]
    have pc2 : s2.rip = relativeAddress base 10 := by
      simp [s1, s2, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at2 {trace : List TraceEvent} (tail : Fetched base s3 trace s14) :=
      fetchedAt (i := skipEpoch) (s := s2) 10 e.image (show s2.ms = none from e.running) pc2 (by decide +kernel) h2 tail
    have h3 : step loadNow s3 = s4 := by
      have h := loadWord s3 .rdx 0 3 e.running
      simpa only [loadNow, s4, now, nowPtr, Regs.get,
        show ((0 : Int) : Word) = 0#64 from rfl, BitVec.add_zero] using h
    have pc3 : s3.rip = relativeAddress base 12 := by
      simp [s1, s2, s3, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at3 {trace : List TraceEvent} (tail : Fetched base s4 trace s14) :=
      fetchedAt (i := loadNow) (s := s3) 12 e.image (show s3.ms = none from e.running) pc3 (by decide +kernel) h3 tail
    have h4 : step saveRecovery s4 = s5 := by
      have h := storeWord s4 0x8c8 e.running
      exact h
    have pc4 : s4.rip = relativeAddress base 15 := by
      simp [s1, s2, s3, s4, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at4 {trace : List TraceEvent} (tail : Fetched base s5 trace s14) :=
      fetchedAt (i := saveRecovery) (s := s4) 15 e.image (show s4.ms = none from e.running) pc4 (by decide +kernel) h4 tail
    have h5 : step loadWindow s5 = s6 := by
      have h := loadWord s5 .rdi 0x8b8 7 e.running
      change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0x8b8}), 7⟩ s5 = s6
      erw [h]
      change { s5 with regs := {s5.regs with rax := mR.readSize .q (conn s + windowOffset)}, rip := s5.rip + 7 } = s6
      rw [winStable]
    have pc5 : s5.rip = relativeAddress base 22 := by
      simp [s1, s2, s3, s4, s5, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at5 {trace : List TraceEvent} (tail : Fetched base s6 trace s14) :=
      fetchedAt (i := loadWindow) (s := s5) 22 imageR (show s5.ms = none from e.running) pc5 (by decide +kernel) h5 tail
    have h6 : step halveWindow s6 = s7 := by
      have h := shiftWord s6 e.running
      exact h
    have pc6 : s6.rip = relativeAddress base 29 := by
      simp [s1, s2, s3, s4, s5, s6, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at6 {trace : List TraceEvent} (tail : Fetched base s7 trace s14) :=
      fetchedAt (i := halveWindow) (s := s6) 29 imageR (show s6.ms = none from e.running) pc6 (by decide +kernel) h6 tail
    have h7 : step saveThreshold s7 = s8 := by
      have h := storeWord s7 0x8c0 e.running
      exact h
    have pc7 : s7.rip = relativeAddress base 32 := by
      simp [s1, s2, s3, s4, s5, s6, s7, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at7 {trace : List TraceEvent} (tail : Fetched base s8 trace s14) :=
      fetchedAt (i := saveThreshold) (s := s7) 32 imageR (show s7.ms = none from e.running) pc7 (by decide +kernel) h7 tail
    have h8 : step checkMinimum s8 = s9 := by
      have h := cmpMinimum s8 e.running
      exact h
    have pc8 : s8.rip = relativeAddress base 39 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at8 {trace : List TraceEvent} (tail : Fetched base s9 trace s14) :=
      fetchedAt (i := checkMinimum) (s := s8) 39 imageT (show s8.ms = none from e.running) pc8 (by decide +kernel) h8 tail
    have h9 : step skipClamp s9 = s10 := by
      have h := branchClamp s9 half s8.flags e.running rfl target2
      rw [h, if_pos branch2]
    have pc9 : s9.rip = relativeAddress base 45 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at9 {trace : List TraceEvent} (tail : Fetched base s10 trace s14) :=
      fetchedAt (i := skipClamp) (s := s9) 45 imageT (show s9.ms = none from e.running) pc9 (by decide +kernel) h9 tail
    have h10 : step clampWindow s10 = s11 := by
      have h := movMinimum s10 e.running
      exact h
    have pc10 : s10.rip = relativeAddress base 47 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at10 {trace : List TraceEvent} (tail : Fetched base s11 trace s14) :=
      fetchedAt (i := clampWindow) (s := s10) 47 imageT (show s10.ms = none from e.running) pc10 (by decide +kernel) h10 tail
    have h11 : step saveWindow s11 = s12 := by
      have h := storeWord s11 0x8b8 e.running
      exact h
    have pc11 : s11.rip = relativeAddress base 52 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at11 {trace : List TraceEvent} (tail : Fetched base s12 trace s14) :=
      fetchedAt (i := saveWindow) (s := s11) 52 imageT (show s11.ms = none from e.running) pc11 (by decide +kernel) h11 tail
    have h12 : step clearStatus s12 = s13 := by
      have h := clearRax s12 e.running
      exact h
    have pc12 : s12.rip = relativeAddress base 59 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at12 {trace : List TraceEvent} (tail : Fetched base s13 trace s14) :=
      fetchedAt (i := clearStatus) (s := s12) 59 imageW (show s12.ms = none from e.running) pc12 (by decide +kernel) h12 tail
    have h13 : step returnInstruction s13 = s14 := by
      have h := ret s13 e.running (by change canonical (mW.readSize .q s.regs.rsp) = true; rw [retStable]; exact e.returnAddress)
      rw [h]; change {s13 with regs := {s13.regs with rsp := s.regs.rsp + 8}, rip := mW.readSize .q s.regs.rsp} = s14; rw [retStable]
    have pc13 : s13.rip = relativeAddress base 61 := by
      simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, relativeAddress, e.pc, BitVec.add_assoc, shifted, cleared, Cpu.undefBit]
    have at13 {trace : List TraceEvent} (tail : Fetched base s14 trace s14) :=
      fetchedAt (i := returnInstruction) (s := s13) 61 imageW (show s13.ms = none from e.running) pc13 (by decide +kernel) h13 tail
    have replay := at0 (at1 (at2 (at3 (at4 (at5 (at6 (at7 (at8 (at9 (at10 (at11 (at12 (at13 (Fetched.done s14))))))))))))))
    simpa [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, loadSent, checkRecovery, skipEpoch, loadNow, saveRecovery, loadWindow, halveWindow, saveThreshold, checkMinimum, skipClamp, clampWindow, saveWindow, clearStatus, returnInstruction, observe, relativeAddress, Ea.addr, Ea.offset, Regs.get,
      e.pc, BitVec.add_assoc, conn, sentPtr, nowPtr, recoveryOffset, thresholdOffset, windowOffset,
      shifted, cleared, Cpu.undefBit] using replay
  · change mW = referenceMemory s
    simp only [referenceMemory, epoch, if_pos, if_neg, transition, halfWord, floorWord, branch2Nat]
    rfl
  · simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, NormalReturn, ambient, status, shifted, cleared, Cpu.undefBit, Flags.sub, Flags.fromResult, Flags.logic, e.running] <;> rfl
  · simp [expectedTrace, epoch, small]

theorem contract : Contract := by
  intro base s e
  by_cases epoch : newEpoch (before s) (sent s)
  · by_cases small : (before s).window.toNat / 2 < minimumWindow
    · exact replayBelowFloor base s e epoch small
    · exact replayAboveFloor base s e epoch small
  · exact replayNoReaction base s e epoch

theorem quic_cc_lost.equal : Expected := by
  constructor <;> exact contract

end Quic.CCLost.X86_64

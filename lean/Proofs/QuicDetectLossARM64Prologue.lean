import Proofs.QuicDetectLossARM64Frame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress

def savePairWords (m : Memory) (p low high : Word) : Memory :=
  (m.write64 p low).write64 (p + 8) high

def stackBase (s : State) : Word := s.sp - 176

def saveRegisters (s : State) : Memory :=
  let stack := stackBase s
  let m := savePairWords s.mem stack (value s 29) (value s 30)
  let m := savePairWords m (stack + 16) (value s 19) (value s 20)
  let m := savePairWords m (stack + 32) (value s 21) (value s 22)
  let m := savePairWords m (stack + 48) (value s 23) (value s 24)
  let m := savePairWords m (stack + 64) (value s 25) (value s 26)
  savePairWords m (stack + 80) (value s 27) (value s 28)

private theorem allocate (base : Word) (s : State) (aligned : s.spAligned = true)
    (low : s.mem.canWrite (stackBase s) 8 = true)
    (high : s.mem.canWrite (stackBase s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-176))) s =
      ((s.setMem (savePairWords s.mem (stackBase s) (value s 29) (value s 30))).writeReg64 .sp
        (stackBase s)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + (-176#64)) 8 && s.mem.canWrite (s.sp + (-176#64) + 8) 8)
    then _ else _) = _
  simp only [← BitVec.sub_eq_add_neg]
  change (if !(s.mem.canWrite (stackBase s) 8 && s.mem.canWrite (stackBase s + 8) 8) then _ else _) = _
  rw [low, high]
  rfl

private theorem save (base : Word) (s : State) (low high : BitVec 5) (offset : Word)
    (aligned : s.spAligned = true)
    (writeLow : s.mem.canWrite (s.sp + offset) 8 = true)
    (writeHigh : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr low) (.gpr high) (.Offset .sp offset)) s =
      (s.setMem (savePairWords s.mem (s.sp + offset) (value s low) (value s high))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8) then _ else _) = _
  rw [writeLow, writeHigh]
  rfl

private def WritableSaved (sp : Word) (start : Nat) (m : Memory) : Prop :=
  ∀ offset : Nat, start ≤ offset → offset % 8 = 0 → offset + 8 ≤ 96 →
    m.canWrite (sp + BitVec.ofNat 64 offset) 8 = true

private theorem savedStore (base sp : Word) (m : Memory) (offset : Nat) (v : Word)
    (image : HasImage base m) (frame : Separated base (4 * words.length) sp 176)
    (writable : WritableSaved sp offset m) (fits : offset + 8 ≤ 96) :
    let n := m.write64 (sp + BitVec.ofNat 64 offset) v
    HasImage base n ∧ WritableSaved sp (offset + 8) n := by
  refine ⟨stableImage base _ m v image (stackWordSeparated base sp offset frame (by omega)), ?_⟩
  intro other after hmod hfit
  have sep := frameWordsSeparated sp other offset (by omega) (by omega) (Or.inr after)
  exact (wordStable m _ _ v sep).2.1.trans (writable other (by omega) hmod hfit)

private theorem savedPair (base sp : Word) (m : Memory) (offset : Nat) (low high : Word)
    (image : HasImage base m) (frame : Separated base (4 * words.length) sp 176)
    (writable : WritableSaved sp offset m) (fits : offset + 16 ≤ 96) :
    let n := savePairWords m (sp + BitVec.ofNat 64 offset) low high
    HasImage base n ∧ WritableSaved sp (offset + 16) n := by
  have lower := savedStore base sp m offset low image frame writable (by omega)
  have upper := savedStore base sp (m.write64 (sp + BitVec.ofNat 64 offset) low)
    (offset + 8) high lower.1 frame lower.2 (by omega)
  simpa only [savePairWords, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc] using upper

private theorem alignedFrame (s : State) (aligned : s.spAligned = true) :
    (s.writeReg64 .sp (stackBase s)).spAligned = true := by
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  change (stackBase s &&& 15#64 == 0#64) = true
  have low := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  rw [BitVec.toNat_and] at low
  change s.sp.toNat &&& (2^4 - 1) = 0 at low
  rw [Nat.and_two_pow_sub_one_eq_mod] at low
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (stackBase s).toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, stackBase, BitVec.toNat_sub]
  change (2^64 - 176 + s.sp.toNat) % 2^64 % 16 = 0
  omega

/-- The linked ARM64 prologue reserves the 176-byte frame and saves all
twelve callee-saved register words before the detector overwrites them. -/
theorem detector_prologue (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 0) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) (stackBase s) 176)
    (writable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canWrite (stackBase s + BitVec.ofNat 64 offset) 8 = true) :
    let sp := stackBase s
    ∃ t, Fetched (program base) s
      [.fetch (addr base 0) 4, .write sp 16, .fetch (addr base 1) 4,
        .fetch (addr base 2) 4, .write (sp + 16) 16,
        .fetch (addr base 3) 4, .write (sp + 32) 16,
        .fetch (addr base 4) 4, .write (sp + 48) 16,
        .fetch (addr base 5) 4, .write (sp + 64) 16,
        .fetch (addr base 6) 4, .write (sp + 80) 16] t ∧
      t.pc = addr base 7 ∧ t.sp = sp ∧ t.mem = saveRegisters s ∧
      t.status = .Running ∧ t.spAligned = true ∧ HasImage base t.mem ∧
      value t 29#5 = sp ∧ ∀ r : BitVec 5, r ≠ 29#5 → value t r = value s r := by
  let sp := stackBase s
  let alloc := Instr.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-176))
  let setupFP := Instr.addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  let m0 := savePairWords s.mem sp (value s 29) (value s 30)
  let a := ((s.setMem m0).writeReg64 .sp sp).setPC (addr base 1)
  let b := (set a 29 sp).setPC (addr base 2)
  have w0 : WritableSaved sp 0 s.mem := fun o _ ha hb => writable o ha hb
  have frame0 : HasImage base m0 ∧ WritableSaved sp 16 m0 := by
    simpa using savedPair base sp s.mem 0 (value s 29) (value s 30) image frame w0 (by decide)
  have e0 : (program base).evalInst alloc s = a := by
    rw [show (program base).evalInst alloc s = _ from allocate base s aligned
      (by simpa using writable 0 (by decide) (by decide)) (writable 8 (by decide) (by decide))]
    simp [a, m0, State.advancePC, State.writeReg64, State.setMem, State.setPC, pc,
      addr, instructionAddress, sp]
  have e1 : (program base).evalInst setupFP a = b := by
    change (set a 29 (AddWithCarry64 sp 0 false).1).advancePC = _
    rw [noCarryAdd]
    simp [a, b, set, State.advancePC, State.writeReg64, State.setMem, State.setPC,
      addr, instructionAddress, BitVec.add_assoc]
  have spAligned : b.spAligned = true := alignedFrame s aligned
  let pair1 := Instr.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)
  let m1 := savePairWords m0 (sp + 16) (value s 19) (value s 20)
  let c := (b.setMem m1).setPC (addr base 3)
  have frame1 : HasImage base m1 ∧ WritableSaved sp 32 m1 :=
    savedPair base sp m0 16 (value s 19) (value s 20) frame0.1 frame frame0.2 (by decide)
  have e2 : (program base).evalInst pair1 b = c := by
    have low := frame0.2 16 (by decide) (by decide) (by decide)
    have high := frame0.2 24 (by decide) (by decide) (by decide)
    have highAddr : sp + 16 + 8 = sp + 24 := by bv_omega
    rw [show (program base).evalInst pair1 b = _ from save base b 19 20 16
      (show b.spAligned = true from spAligned) low (by change m0.canWrite (sp + 16 + 8) 8 = true; rw [highAddr]; exact high)]
    have lowReg : value b 19 = value s 19 := by
      simp [b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have highReg : value b 20 = value s 20 := by
      simp [b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [lowReg, highReg]
    simp [c, b, m1, State.advancePC, State.setMem, State.setPC, addr,
      instructionAddress, BitVec.add_assoc] <;> rfl
  let pair2 := Instr.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)
  let m2 := savePairWords m1 (sp + 32) (value s 21) (value s 22)
  let d := (c.setMem m2).setPC (addr base 4)
  have frame2 : HasImage base m2 ∧ WritableSaved sp 48 m2 :=
    savedPair base sp m1 32 (value s 21) (value s 22) frame1.1 frame frame1.2 (by decide)
  have e3 : (program base).evalInst pair2 c = d := by
    have low := frame1.2 32 (by decide) (by decide) (by decide)
    have high := frame1.2 40 (by decide) (by decide) (by decide)
    have highAddr : sp + 32 + 8 = sp + 40 := by bv_omega
    rw [show (program base).evalInst pair2 c = _ from save base c 21 22 32
      (show c.spAligned = true from spAligned) low (by change m1.canWrite (sp + 32 + 8) 8 = true; rw [highAddr]; exact high)]
    have lowReg : value c 21 = value s 21 := by
      simp [c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have highReg : value c 22 = value s 22 := by
      simp [c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [lowReg, highReg]
    simp [d, c, m2, State.advancePC, State.setMem, State.setPC, addr,
      instructionAddress, BitVec.add_assoc] <;> rfl
  let pair3 := Instr.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)
  let m3 := savePairWords m2 (sp + 48) (value s 23) (value s 24)
  let e := (d.setMem m3).setPC (addr base 5)
  have frame3 : HasImage base m3 ∧ WritableSaved sp 64 m3 :=
    savedPair base sp m2 48 (value s 23) (value s 24) frame2.1 frame frame2.2 (by decide)
  have e4 : (program base).evalInst pair3 d = e := by
    have low := frame2.2 48 (by decide) (by decide) (by decide)
    have high := frame2.2 56 (by decide) (by decide) (by decide)
    have highAddr : sp + 48 + 8 = sp + 56 := by bv_omega
    rw [show (program base).evalInst pair3 d = _ from save base d 23 24 48
      (show d.spAligned = true from spAligned) low (by change m2.canWrite (sp + 48 + 8) 8 = true; rw [highAddr]; exact high)]
    have lowReg : value d 23 = value s 23 := by
      simp [d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have highReg : value d 24 = value s 24 := by
      simp [d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [lowReg, highReg]
    simp [e, d, m3, State.advancePC, State.setMem, State.setPC, addr,
      instructionAddress, BitVec.add_assoc] <;> rfl
  let pair4 := Instr.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)
  let m4 := savePairWords m3 (sp + 64) (value s 25) (value s 26)
  let f := (e.setMem m4).setPC (addr base 6)
  have frame4 : HasImage base m4 ∧ WritableSaved sp 80 m4 :=
    savedPair base sp m3 64 (value s 25) (value s 26) frame3.1 frame frame3.2 (by decide)
  have e5 : (program base).evalInst pair4 e = f := by
    have low := frame3.2 64 (by decide) (by decide) (by decide)
    have high := frame3.2 72 (by decide) (by decide) (by decide)
    have highAddr : sp + 64 + 8 = sp + 72 := by bv_omega
    rw [show (program base).evalInst pair4 e = _ from save base e 25 26 64
      (show e.spAligned = true from spAligned) low (by change m3.canWrite (sp + 64 + 8) 8 = true; rw [highAddr]; exact high)]
    have lowReg : value e 25 = value s 25 := by
      simp [e, d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have highReg : value e 26 = value s 26 := by
      simp [e, d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [lowReg, highReg]
    simp [f, e, m4, State.advancePC, State.setMem, State.setPC, addr,
      instructionAddress, BitVec.add_assoc] <;> rfl
  let pair5 := Instr.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)
  let m5 := savePairWords m4 (sp + 80) (value s 27) (value s 28)
  let t := (f.setMem m5).setPC (addr base 7)
  have frame5 : HasImage base m5 ∧ WritableSaved sp 96 m5 :=
    savedPair base sp m4 80 (value s 27) (value s 28) frame4.1 frame frame4.2 (by decide)
  have e6 : (program base).evalInst pair5 f = t := by
    have low := frame4.2 80 (by decide) (by decide) (by decide)
    have high := frame4.2 88 (by decide) (by decide) (by decide)
    have highAddr : sp + 80 + 8 = sp + 88 := by bv_omega
    rw [show (program base).evalInst pair5 f = _ from save base f 27 28 80
      (show f.spAligned = true from spAligned) low (by change m4.canWrite (sp + 80 + 8) 8 = true; rw [highAddr]; exact high)]
    have lowReg : value f 27 = value s 27 := by
      simp [f, e, d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have highReg : value f 28 = value s 28 := by
      simp [f, e, d, c, b, a, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    rw [lowReg, highReg]
    simp [t, f, m5, State.advancePC, State.setMem, State.setPC, addr,
      instructionAddress, BitVec.add_assoc] <;> rfl
  have run6 := stepAt base f t t ⟨6, by decide⟩ pair5 frame4.1 running rfl
    (by decide +kernel) e6 (.done t)
  have run5 := stepAt base e f t ⟨5, by decide⟩ pair4 frame3.1 running rfl
    (by decide +kernel) e5 run6
  have run4 := stepAt base d e t ⟨4, by decide⟩ pair3 frame2.1 running rfl
    (by decide +kernel) e4 run5
  have run3 := stepAt base c d t ⟨3, by decide⟩ pair2 frame1.1 running rfl
    (by decide +kernel) e3 run4
  have run2 := stepAt base b c t ⟨2, by decide⟩ pair1 frame0.1 running rfl
    (by decide +kernel) e2 run3
  have run1 := stepAt base a b t ⟨1, by decide⟩ setupFP frame0.1 running rfl
    (by decide +kernel) e1 run2
  have run0 := stepAt base s a t ⟨0, by decide⟩ alloc image running pc
    (by decide +kernel) e0 run1
  refine ⟨t, ?_, rfl, rfl, rfl, running, spAligned, frame5.1, ?_, ?_⟩
  · simpa only [observe, alloc, setupFP, pair1, pair2, pair3, pair4, pair5, pc,
      show a.pc = addr base 1 from rfl, show b.pc = addr base 2 from rfl, show c.pc = addr base 3 from rfl,
      show d.pc = addr base 4 from rfl, show e.pc = addr base 5 from rfl, show f.pc = addr base 6 from rfl,
      show s.readReg64 .sp + (-176) = sp by simp [sp, stackBase, BitVec.sub_eq_add_neg, State.readReg64],
      show b.readReg64 .sp = sp from rfl, show c.readReg64 .sp = sp from rfl,
      show d.readReg64 .sp = sp from rfl, show e.readReg64 .sp = sp from rfl,
      show f.readReg64 .sp = sp from rfl] using run0
  · simp [a, b, c, d, e, f, t, set, value, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, sp]
  · intro r other
    simp [a, b, c, d, e, f, t, set, value, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, other]

end Quic.DetectLoss.ARM64

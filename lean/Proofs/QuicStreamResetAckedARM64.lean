import Requirements.QuicStreamResetAckedARM64Equal

namespace Quic.StreamResetAcked.ARM64

open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (i : Fin words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem word_load (s : State) (base offset : BitVec 64) (destination : BitVec 5)
    (readable : s.mem.canRead (s.readReg64 (.gpr 0) + offset) 8 = true) :
    (program base).evalInst
      (.ldr .W64 .X64 false (.gpr destination) (.Offset (.gpr 0) offset)) s =
      (s.writeReg64 (.gpr destination)
        (s.mem.read64 (s.readReg64 (.gpr 0) + offset))).advancePC := by
  change s.mem.canRead (s.regs.read 0#5 + offset) 8 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, readable,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC]

theorem output_store (s : State) (base : BitVec 64)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 0)) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 9)))).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 8 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, writable, State.readReg64]

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 20 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 5 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte output store preserves every instruction word when the
output is separated from all 20 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 20 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded

theorem prefix_next (base : BitVec 64) (s : State) (i : Fin words.length) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt))
      (executePrefix base s i.val) = executePrefix base s (i.val + 1) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with h | h | h | h | h <;> simp [executePrefix, instructions, h]

theorem step_prefix (base : BitVec 64) (s : State) (i : Fin words.length)
    (loaded : HasImage base (executePrefix base s i.val).mem)
    (running : (executePrefix base s i.val).status = .Running)
    (pc : (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) (executePrefix base s i.val) (executePrefix base s (i.val + 1)) := by
  rw [← prefix_next base s i]
  exact step_instruction loaded running i pc

private theorem read8_write8_ne (m : Memory) (pointer address : BitVec 64) (value : BitVec 8)
    (outside : address ≠ pointer) : (m.write8 pointer value).read8 address = m.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

/-- Writing a 64-bit output does not alter any byte outside its eight-byte span. -/
theorem write64_frame (m : Memory) (pointer address value : BitVec 64)
    (outside : ∀ i, i < 8 → address ≠ pointer + BitVec.ofNat 64 i) :
    (m.write64 pointer value).read8 address = m.read8 address := by
  simp only [Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ _ _ (by simpa using outside 7 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 6 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 5 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 4 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 3 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 2 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 1 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 0 (by decide))]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']


theorem counted_replay_conditional (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    CountedSteps (program base) 5 s (executeDecoded base s) := by
  have one (i : Fin words.length) := step_prefix base s i (ready i).1 (ready i).2.1 (ready i).2.2
  have run : CountedSteps (program base) 5 (executePrefix base s 0) (executePrefix base s 5) := by
    refine .next (one ⟨0, by decide⟩) ?_
    refine .next (one ⟨1, by decide⟩) ?_
    refine .next (one ⟨2, by decide⟩) ?_
    refine .next (one ⟨3, by decide⟩) ?_
    refine .next (one ⟨4, by decide⟩) ?_
    exact .zero _
  simpa [executePrefix, executeDecoded, instructions] using run

def afterLoad (s : State) : State :=
  (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 0)))).advancePC

def afterMark (s : State) : State :=
  ((afterLoad s).writeReg64 (.gpr 9) (referenceValue s)).advancePC

def afterStore (s : State) : State :=
  ((afterMark s).setMem (s.mem.write64 (s.readReg64 (.gpr 0)) (referenceValue s))).advancePC

def afterClear (s : State) : State := ((afterStore s).writeReg64 (.gpr 0) 0).advancePC

theorem prefix_one (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    executePrefix base s 1 = afterLoad s := by
  simpa [executePrefix, instructions, afterLoad] using word_load s base 0 9 (by simpa using e.readable)

theorem prefix_two (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    executePrefix base s 2 = afterMark s := by
  have h := prefix_next base s ⟨1, by decide⟩
  change (program base).evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 64)
    (executePrefix base s 1) = executePrefix base s 2 at h
  rw [prefix_one base s e] at h
  rw [← h]
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, afterMark, afterLoad,
    State.readReg, State.writeReg, State.writeReg64, State.readReg64, State.advancePC, RegFile.write, RegFile.read,
    referenceValue, Quic.StreamResetAcked.mark]

theorem prefix_three (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    executePrefix base s 3 = afterStore s := by
  have h := prefix_next base s ⟨2, by decide⟩
  change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0))
    (executePrefix base s 2) = executePrefix base s 3 at h
  rw [prefix_two base s e] at h
  rw [← h, output_store]
  · simp [afterStore, afterMark, afterLoad, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write]
  · simpa [afterMark, afterLoad, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write] using e.writable

theorem prefix_four (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    executePrefix base s 4 = afterClear s := by
  have h := prefix_next base s ⟨3, by decide⟩
  change ((executePrefix base s 3).writeReg64 (.gpr 0) 0).advancePC = executePrefix base s 4 at h
  rw [prefix_three base s e] at h
  exact h.symm

theorem prefix_five (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    executeDecoded base s = (afterClear s).setPC ((afterClear s).readReg64 (.gpr 30)) := by
  have h := prefix_next base s ⟨4, by decide⟩
  change (executePrefix base s 4).setPC ((executePrefix base s 4).readReg64 (.gpr 30)) =
    executeDecoded base s at h
  rw [prefix_four base s e] at h
  exact h.symm

theorem ready_from_entry (base : BitVec 64) (s : State) (e : EqualEntry base s)
    (i : Fin words.length) :
    HasImage base (executePrefix base s i.val).mem ∧
    (executePrefix base s i.val).status = .Running ∧
    (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have stored (v : BitVec 64) : HasImage base (s.mem.write64 (s.readReg64 (.gpr 0)) v) :=
    preserveImage64 e.image e.flagsCode v
  change ∀ v, HasImage base (s.mem.write64 (s.regs.regs 0#5) v) at stored
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with h | h | h | h | h <;> rw [h]
  all_goals try simp only [prefix_one base s e, prefix_two base s e, prefix_three base s e, prefix_four base s e]
  all_goals simp [    afterClear, afterStore, afterMark, afterLoad, executePrefix, State.readReg64, State.writeReg64,
    State.setMem, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc, e.image, stored,
    e.running, e.pc]

theorem modeledTrace_fixed (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) := by
  change [observe (executePrefix base s 0) instructions[0]!, observe (executePrefix base s 1) instructions[1]!,
    observe (executePrefix base s 2) instructions[2]!, observe (executePrefix base s 3) instructions[3]!,
    observe (executePrefix base s 4) instructions[4]!] = _
  simp only [prefix_one base s e, prefix_two base s e, prefix_three base s e, prefix_four base s e]
  simp [    observe, expectedTrace, instructions, afterClear, afterStore, afterMark, afterLoad, executePrefix,
    State.readReg64, State.writeReg64, State.setMem, State.advancePC, RegFile.read, RegFile.write,
    BitVec.add_assoc, e.pc]

theorem statusGuarantee : StatusGuarantee := by
  intro base s e
  rw [prefix_five base s e]
  simp [afterClear, afterStore, afterMark, afterLoad, State.readReg64, State.writeReg64,
    State.setPC, State.setMem, State.advancePC, RegFile.read, RegFile.write, Quic.StreamResetAcked.status, e.running]

theorem exactEffect : ExactEffect := by
  intro base s e
  rw [prefix_five base s e]
  simp [afterClear, afterStore, afterMark, afterLoad, State.readReg64, State.writeReg64,
    State.setPC, State.setMem, State.advancePC, RegFile.read, RegFile.write, ambient]

theorem referenceGuarantee : ReferenceGuarantee := by
  intro base s e
  rw [(exactEffect base s e).1, read64_write64]

theorem priorIndependent : PriorIndependent := by
  intro b c s t hs ht same
  rw [referenceGuarantee b s hs, referenceGuarantee c t ht, same]

theorem accessAndFrame : AccessAndFrame := by
  intro base s e
  refine ⟨modeledTrace_fixed base s e, ?_⟩
  intro address outside
  rw [(exactEffect base s e).1]
  exact write64_frame s.mem (s.readReg64 (.gpr 0)) address _ outside

theorem callGuarantee : CallGuarantee := by
  intro base s e
  have h := statusGuarantee base s e
  refine ⟨h.1, ?_, ?_, h.2, ?_, (exactEffect base s e).2⟩
  all_goals rw [prefix_five base s e]
  · simp [afterClear, afterStore, afterMark, afterLoad, State.readReg64, State.writeReg64,
      State.setPC, State.setMem, State.advancePC, RegFile.read, RegFile.write]
  · rfl
  · intro i h0 h9
    change i ≠ 0#5 at h0
    change i ≠ 9#5 at h9
    simp [afterClear, afterStore, afterMark, afterLoad, State.readReg64, State.writeReg64,
      State.setPC, State.setMem, State.advancePC, RegFile.read, RegFile.write, h0, h9]

theorem fetchedSteps : FetchedSteps := by
  intro base s e
  exact counted_replay_conditional base s (ready_from_entry base s e)

theorem publicTrace : PublicTrace := by
  intro base s t hs ht hp
  rw [modeledTrace_fixed base s hs, modeledTrace_fixed base t ht, hp]
  simp [expectedTrace]

theorem traceCoverage : TraceCoverage := by
  intro base s e
  rw [modeledTrace_fixed base s e]
  exact ⟨rfl, rfl⟩

theorem equal : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, fetchedSteps, fetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.StreamResetAcked.ARM64

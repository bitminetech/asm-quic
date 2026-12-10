import Models.QuicRingFreeARM64
import Requirements.QuicRingFreeARM64Equal

namespace Quic.RingFree.ARM64

open Arm64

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
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 1) 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2)))).advancePC := by
  change s.mem.canWrite (s.regs.read 1#5) 8 = true at writable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, writable, State.readReg64]

def afterLoads (s : State) : State :=
  let a := s.readReg64 (.gpr 0)
  let s1 := (s.writeReg64 (.gpr 2) (s.mem.read64 (a + 0x8a8))).advancePC
  (s1.writeReg64 (.gpr 3) (s.mem.read64 (a + 0x898))).advancePC

theorem two_loads (s : State) (base : BitVec 64)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true) :
    let a := s.readReg64 (.gpr 0)
    let s1 := (s.writeReg64 (.gpr 2) (s.mem.read64 (a + 0x8a8))).advancePC
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8a8)) s = s1 ∧
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x898)) s1 =
      afterLoads s := by
  dsimp only
  constructor
  · exact word_load s base 0x8a8 2 h0
  · have h := word_load (s.writeReg64 (.gpr 2)
        (s.mem.read64 (s.readReg64 (.gpr 0) + 0x8a8))).advancePC base 0x898 3
    simpa [afterLoads, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write] using h (by simpa [State.readReg64, State.writeReg64,
        State.advancePC, RegFile.read, RegFile.write] using h1)

def compareFlags (a b : BitVec 64) : PState :=
  (AddWithCarry64 a (~~~b) true).2

theorem compare_carry (a b : BitVec 64) :
    (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem compare_instruction (s : State) (base : BitVec 64) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 2)) (s.readReg64 (.gpr 3)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPState]

theorem select_instruction (s : State) (base : BitVec 64) :
    (program base).evalInst (.condSelect .W64 .CSINC (.gpr 2) .xzr .xzr .CS) s =
      (s.writeReg64 (.gpr 2) (if s.pstate.c then 0 else 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, ConditionHolds]

def afterCompare (s : State) : State :=
  let t := afterLoads s
  (t.setPState (compareFlags (t.readReg64 (.gpr 2)) (t.readReg64 (.gpr 3)))).advancePC

def afterSelect (s : State) : State :=
  let t := afterCompare s
  (t.writeReg64 (.gpr 2) (if t.pstate.c then 0 else 1)).advancePC

theorem selected_reference (s : State) :
    (afterSelect s).readReg64 (.gpr 2) = referenceValue s := by
  simp only [afterSelect, afterCompare, afterLoads, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write]
  rw [compare_carry]
  simp only [referenceValue, Quic.RingFree.available, UInt64.toNat, State.readReg64,
    RegFile.read]
  by_cases h : (s.mem.read64 (s.regs.regs 0#5 + 2216#64)).toNat <
      (s.mem.read64 (s.regs.regs 0#5 + 2200#64)).toNat
  · simp [h, Nat.not_le_of_gt h]
  · simp [h, Nat.le_of_not_gt h]

theorem prefix_four (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true) :
    executePrefix base s 4 = afterSelect s := by
  have loads := two_loads s base h0 h1
  dsimp only at loads
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
  rw [loads.1, loads.2, compare_instruction, select_instruction]
  rfl

theorem selected_frame (s : State) :
    (afterSelect s).mem = s.mem ∧
    (afterSelect s).readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
    (afterSelect s).readReg64 (.gpr 30) = s.readReg64 (.gpr 30) ∧
    (afterSelect s).sp = s.sp ∧ (afterSelect s).status = s.status := by
  simp [afterSelect, afterCompare, afterLoads, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write]

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 28 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 7 := i.isLt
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
output is separated from all 28 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 28 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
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
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with h | h | h | h | h | h | h <;> simp [executePrefix, instructions, h]

theorem step_prefix (base : BitVec 64) (s : State) (i : Fin words.length)
    (loaded : HasImage base (executePrefix base s i.val).mem)
    (running : (executePrefix base s i.val).status = .Running)
    (pc : (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) (executePrefix base s i.val) (executePrefix base s (i.val + 1)) := by
  rw [← prefix_next base s i]
  exact step_instruction loaded running i pc

theorem prefix_one (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true) :
    executePrefix base s 1 =
      (s.writeReg64 (.gpr 2) (s.mem.read64 (s.readReg64 (.gpr 0) + 0x8a8))).advancePC := by
  simpa [executePrefix, instructions] using word_load s base 0x8a8 2 h0

theorem prefix_two (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true) :
    executePrefix base s 2 = afterLoads s := by
  have loads := two_loads s base h0 h1
  dsimp only at loads
  simp only [executePrefix, instructions, List.take, List.foldl_cons, List.foldl_nil]
  rw [loads.1, loads.2]

theorem prefix_three (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true) :
    executePrefix base s 3 = afterCompare s := by
  have h := prefix_next base s ⟨2, by decide⟩
  change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0)
    (executePrefix base s 2) = executePrefix base s 3 at h
  rw [prefix_two base s h0 h1, compare_instruction] at h
  exact h.symm

theorem prefix_five (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    executePrefix base s 5 =
      ((afterSelect s).setMem (s.mem.write64 (s.readReg64 (.gpr 1))
        (referenceValue s))).advancePC := by
  have grant : (afterSelect s).mem.canWrite ((afterSelect s).readReg64 (.gpr 1)) 8 = true := by
    rw [(selected_frame s).1, (selected_frame s).2.1]
    exact writable
  have h := prefix_next base s ⟨4, by decide⟩
  change (program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 1) 0))
    (executePrefix base s 4) = executePrefix base s 5 at h
  rw [prefix_four base s h0 h1, output_store _ base grant,
    (selected_frame s).1, (selected_frame s).2.1, selected_reference] at h
  exact h.symm

theorem prefix_six (base : BitVec 64) (s : State) :
    executePrefix base s 6 = ((executePrefix base s 5).writeReg64 (.gpr 0) 0).advancePC := by
  have h := prefix_next base s ⟨5, by decide⟩
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0)
    (executePrefix base s 5) = executePrefix base s 6 at h
  exact h.symm

theorem prefix_seven (base : BitVec 64) (s : State) :
    executePrefix base s 7 =
      (executePrefix base s 6).setPC ((executePrefix base s 6).readReg64 (.gpr 30)) := by
  have h := prefix_next base s ⟨6, by decide⟩
  change (program base).evalInst (.ret (.gpr 30))
    (executePrefix base s 6) = executePrefix base s 7 at h
  exact h.symm

theorem decoded_effect (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true) :
    (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1)) (referenceValue s) ∧
    (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧
    (executeDecoded base s).pc = s.readReg64 (.gpr 30) ∧
    (executeDecoded base s).sp = s.sp ∧ (executeDecoded base s).status = s.status := by
  have same : executeDecoded base s = executePrefix base s 7 := rfl
  rw [same, prefix_seven, prefix_six, prefix_five base s h0 h1 writable]
  simp [State.setPC, State.advancePC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, selected_frame]
  simpa [State.readReg64, RegFile.read] using (selected_frame s).2.2.1

set_option maxHeartbeats 3000000 in
theorem ready_from_entry (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  have stored (v : BitVec 64) : HasImage base (s.mem.write64 (s.readReg64 (.gpr 1)) v) :=
    preserveImage64 e.image e.outputCode v
  change ∀ v, HasImage base (s.mem.write64 (s.regs.regs 1#5) v) at stored
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by
    have bound := i.isLt
    simp only [words, List.length_cons, List.length_nil] at bound
    omega
  rcases cases with z | z | z | z | z | z | z <;> rw [z]
  all_goals try simp only [prefix_six, prefix_five base s e.readCount e.readCapacity e.writable,
    prefix_four base s e.readCount e.readCapacity, prefix_three base s e.readCount e.readCapacity,
    prefix_two base s e.readCount e.readCapacity, prefix_one base s e.readCount]
  all_goals simp [executePrefix, afterSelect, afterCompare, afterLoads, instructions,
    State.readReg64, State.writeReg64, State.setPState, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc, e.image, stored, e.running, e.pc]

/-- Seven actual fetched ARM steps, conditional on the prefix conditions.
    Discharging those conditions from the entry contract remains separate. -/
theorem counted_replay_conditional (base : BitVec 64) (s : State)
    (ready : ∀ i : Fin words.length,
      HasImage base (executePrefix base s i.val).mem ∧
      (executePrefix base s i.val).status = .Running ∧
      (executePrefix base s i.val).pc = base + BitVec.ofNat 64 (4 * i.val)) :
    CountedSteps (program base) 7 s (executeDecoded base s) := by
  have one (i : Fin words.length) := step_prefix base s i (ready i).1 (ready i).2.1 (ready i).2.2
  have run : CountedSteps (program base) 7 (executePrefix base s 0) (executePrefix base s 7) := by
    refine .next (one ⟨0, by decide⟩) ?_
    refine .next (one ⟨1, by decide⟩) ?_
    refine .next (one ⟨2, by decide⟩) ?_
    refine .next (one ⟨3, by decide⟩) ?_
    refine .next (one ⟨4, by decide⟩) ?_
    refine .next (one ⟨5, by decide⟩) ?_
    refine .next (one ⟨6, by decide⟩) ?_
    exact .zero _
  simpa [executePrefix, executeDecoded, instructions] using run

/-- Seven fetched instructions implement the reference output and return
    state under the fixed entry contract. -/
theorem fetched_effect (base : BitVec 64) (s : State) (e : EqualEntry base s) :
    CountedSteps (program base) 7 s (executeDecoded base s) ∧
    (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1)) (referenceValue s) ∧
    (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧
    (executeDecoded base s).pc = s.readReg64 (.gpr 30) ∧
    (executeDecoded base s).sp = s.sp ∧ (executeDecoded base s).status = .Running := by
  have run := counted_replay_conditional base s (ready_from_entry base s e)
  have effect := decoded_effect base s e.readCount e.readCapacity e.writable
  exact ⟨run, effect.1, effect.2.1, effect.2.2.1, effect.2.2.2.1,
    effect.2.2.2.2.trans e.running⟩

end Quic.RingFree.ARM64

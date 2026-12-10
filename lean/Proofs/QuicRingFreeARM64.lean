import Models.QuicRingFreeARM64
import Reference.QuicRingFree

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

end Quic.RingFree.ARM64

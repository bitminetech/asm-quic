import Expected.QuicPersistentCongestionARM64Execution
import Proofs.QuicPersistentCongestionARM64Decode
import Proofs.QuicPersistentCongestionARM64Steps

namespace Quic.PersistentCongestion.ARM64

open Arm64
open Quic.CCLost (relativeAddress)

private theorem fetch_at (base : Word) (m : Memory) (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨align, execute, contents⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  simp only [program, Program.fetchMem, align, execute, contents, decodes, Bool.not_true]
  rfl

private def Remaining (base : Word) (initial current : State) (budget : Nat) : Prop :=
  ∃ t trace, Fetched (program base) current trace t ∧ t.mem = referenceMemory initial ∧
    NormalReturn initial t ∧ trace.length ≤ budget

private theorem step_at {base : Word} {initial current : State} {budget : Nat}
    (i : Fin words.length) (loaded : HasImage base current.mem)
    (running : current.status = .Running)
    (pc : current.pc = relativeAddress base (4 * i.val))
    (tail : Remaining base initial ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) current)
      budget) : Remaining base initial current (budget + 1) := by
  obtain ⟨t, trace, fetched, memory, returned, bounded⟩ := tail
  refine ⟨t, _, Fetched.next running ?_ fetched, memory, returned, ?_⟩
  · rw [pc]
    exact fetch_at base current.mem loaded i
  · simpa using Nat.succ_le_succ bounded

private theorem finish {base : Word} {initial current : State}
    (memory : current.mem = referenceMemory initial) (returned : NormalReturn initial current) :
    Remaining base initial current budget :=
  ⟨current, [], Fetched.done current, memory, returned, Nat.zero_le budget⟩

set_option linter.unusedSimpArgs false in
theorem no_reaction_if_variance_overflows : VarianceOverflowExpected := by
  intro base s e tooLarge
  have refuses : ¬ ((before s).duration < (s.mem.read64 (spanPtr s)).toNat) := by
    have semantics := arithmetic (s.mem.read64 (spanPtr s)) (before s)
    simp only [exceedsChecked, if_neg tooLarge] at semantics
    exact fun h => by simp [h] at semantics
  have noWrite : referenceMemory s = s.mem := by simp [referenceMemory, refuses]
  suffices run : Remaining base s s 5 by simpa only [Remaining, noWrite] using run
  let current1 := (s.writeReg64 (.gpr 2) (before s).variance).advancePC
  let current2 := (current1.writeReg64 (.gpr 3) ((before s).variance >>> 62)).advancePC
  let afterJump := current2.setPC (relativeAddress base 100)
  let afterStatus := (afterJump.writeReg64 (.gpr 0) 0).advancePC
  let afterReturn := afterStatus.setPC (s.readReg64 (.gpr 30))
  refine step_at ⟨0, by decide⟩ e.image e.running (by simpa [relativeAddress] using e.pc) ?_
  change Remaining base s ((program base).evalInst
    (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8e8)) s) 4
  rw [load_word _ _ _ _ _ e.readVariance]
  change Remaining base s current1 4
  refine step_at ⟨1, by decide⟩ e.image e.running ?_ ?_
  · simp [current1, State.advancePC, State.setPC, State.writeReg64, e.pc, relativeAddress]
  · change Remaining base s ((program base).evalInst
      (.bitfield .W64 .UBFM (.gpr 3) (.gpr 2) 62 63) current1) 3
    rw [lsr_inst]
    simp only [current1, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, if_pos, Nat.reduceMul]
    change Remaining base s current2 3
    refine step_at ⟨2, by decide⟩ e.image e.running ?_ ?_
    · simp [current2, current1, State.advancePC, State.setPC, State.writeReg64, e.pc,
        relativeAddress, BitVec.add_assoc]
    · change Remaining base s ((program base).evalInst (.cbz .W64 true (.gpr 3) 92) current2) 2
      rw [cbnz_inst]
      have shifted : current2.readReg64 (.gpr 3) = (before s).variance >>> 62 := by
        simp [current2, State.advancePC, State.setPC, State.writeReg64, State.readReg64,
          RegFile.write, RegFile.read]
      rw [shifted, if_neg tooLarge]
      have jumped : current2.setPC (current2.pc + 92) = afterJump := by
        simp [afterJump, current2, current1, State.advancePC, State.setPC, State.writeReg64,
          e.pc, relativeAddress, BitVec.add_assoc]
      rw [jumped]
      refine step_at ⟨25, by decide⟩ e.image e.running (by rfl) ?_
      change Remaining base s ((program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) afterJump) 1
      rw [mov_inst]
      change Remaining base s afterStatus 1
      refine step_at ⟨26, by decide⟩ e.image e.running ?_ ?_
      · simp [afterStatus, afterJump, State.advancePC, State.setPC, State.writeReg64,
          relativeAddress, BitVec.add_assoc]
      · change Remaining base s ((program base).evalInst (.ret (.gpr 30)) afterStatus) 0
        rw [ret_inst]
        have link : afterStatus.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) := by
          simp [afterStatus, afterJump, current2, current1, State.advancePC, State.setPC,
            State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
        rw [link]
        change Remaining base s afterReturn 0
        refine finish (current := afterReturn) noWrite.symm ?_
        refine ⟨rfl, e.running, rfl, ?_, rfl⟩
        intro r nonzero notTwo notThree
        change r ≠ 0#5 at nonzero
        change r ≠ 2#5 at notTwo
        change r ≠ 3#5 at notThree
        simp [afterReturn, afterStatus, afterJump, current2, current1, State.advancePC, State.setPC,
          State.writeReg64, RegFile.write, RegFile.read, nonzero, notTwo, notThree]

end Quic.PersistentCongestion.ARM64

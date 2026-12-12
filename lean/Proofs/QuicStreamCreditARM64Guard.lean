import Proofs.QuicStreamCreditARM64Steps

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option linter.unusedSimpArgs false

def plain (base : Address) (i : Nat) : Access := ⟨site base i, 4, none, none⟩
def readAt (base : Address) (i : Nat) (a : Address) : Access := ⟨site base i, 4, some (a, 8), none⟩

structure Ready (base stop : Address) (s : Machine) : Prop where
  loaded : HasImage base s.mem
  live : s.status = .Running
  apart : ∀ i < words.length, site base i ≠ stop

theorem atStep {base stop : Address} {s t : Machine} {i : Nat} {e : Access}
    (ready : Ready base stop s) (inside : i < words.length) (pc : s.pc = site base i)
    (event : observation instructions[i]! s = e) (evalEq : eval (program base) i s = t) :
    Walk base stop [e] s t := by
  rw [← event]
  exact .cons inside pc ready.loaded ready.live (pc ▸ ready.apart i inside) evalEq (.nil _)

def guardTrace (base : Address) (b : Buffers) (flags : Word) : List Access :=
  [plain base 0, readAt base 1 (address b.stream streamFlagsOffset),
    plain base 2, plain base 3] ++
    (if flags &&& receiveDone = 0 then
      [readAt base 4 (address b.stream streamFinalOffset), plain base 5, plain base 6]
    else [])

def guardDest (flags final : Word) : Nat :=
  if flags &&& receiveDone = 0 ∧ final = noFinal then 7 else 21

private def tstFlags (v : Word) : PState :=
  {n := v.msb, z := v == 0, c := false, v := false}

abbrev reg (s : Machine) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

theorem streamGuard (base stop : Address) (s : Machine)
    (ready : Ready base stop s) (start : s.pc = site base 0)
    (flagsReadable : s.mem.canRead (reg s 2 + 48) 8 = true)
    (finalReadable : s.mem.canRead (reg s 2 + 328) 8 = true) :
    let flags := readWord s 2 48
    let final := readWord s 2 328
    ∃ t, Walk base stop (guardTrace base (buffers s) flags) s t ∧
      t.pc = site base (guardDest flags final) ∧ t.status = .Running ∧
      t.mem = s.mem ∧ reg t 15 = maxWord ∧ reg t 9 = flags ∧
      preserved s t ∧ buffers t = buffers s := by
  intro flags final
  let q1 := (s.writeReg64 (.gpr 15) maxWord).setPC (site base 1)
  let q2 := (q1.writeReg64 (.gpr 9) flags).setPC (site base 2)
  let q3 := (q2.setPState (tstFlags (flags &&& receiveDone))).setPC (site base 3)
  have w0 : Walk base stop [plain base 0] s q1 := by
    apply atStep ready (by decide) start
    · simp [observation, instructions, plain, start]
    · change (s.writeReg64 (.gpr 15) maxWord).advancePC = q1
      exact advance base 0 _ start
  have w1 : Walk base stop [readAt base 1 (address (buffers s).stream 48)] q1 q2 := by
    apply atStep (i := 1) (show Ready base stop q1 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
    · rfl
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 2) 48)) q1 = _
      rw [loadWord _ q1 9 2 48 flagsReadable]
      exact advance base 1 _ rfl
  have w2 : Walk base stop [plain base 2] q2 q3 := by
    apply atStep (i := 2) (show Ready base stop q2 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
    · rfl
    · have same := advance base 2 (q2.setPState (tstFlags (flags &&& receiveDone))) rfl
      change eval (program base) 2 q2 = (q2.setPState (tstFlags (flags &&& receiveDone))).setPC (site base 3)
      rw [← same]
      simp [eval, instructions, Program.evalInst, execInstWithSvc, execLogicalImm,
          evalLogical, tstFlags, receiveDone, q2, q1, State.setPState, State.setPC,
          State.writeReg, State.writeReg64, State.readReg, State.readReg64, RegFile.read, RegFile.write]
  have w012 := (w0.append w1).append w2
  by_cases openFlag : flags &&& receiveDone = 0
  · let q4 := q3.setPC (site base 4)
    let q5 := (q4.writeReg64 (.gpr 10) final).setPC (site base 5)
    let q6 := (q5.setPState (AddWithCarry64 final 1 false).2).setPC (site base 6)
    let t := q6.setPC (site base (guardDest flags final))
    have w3 : Walk base stop [plain base 3] q3 q4 := by
      apply atStep (i := 3) (show Ready base stop q3 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
      · rfl
      · change (if !(tstFlags (flags &&& receiveDone)).z then q3.setPC (q3.pc + 72)
          else q3.advancePC) = q4
        simp only [tstFlags, openFlag, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false]
        exact advance base 3 _ rfl
    have w4 : Walk base stop [readAt base 4 (address (buffers s).stream 328)] q4 q5 := by
      apply atStep (i := 4) (show Ready base stop q4 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
      · rfl
      · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 2) 328)) q4 = _
        rw [loadWord _ q4 10 2 328 finalReadable]
        exact advance base 4 _ rfl
    have w5 : Walk base stop [plain base 5] q5 q6 := by
      apply atStep (i := 5) (show Ready base stop q5 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
      · rfl
      · have same := advance base 5 (q5.setPState (AddWithCarry64 final 1 false).2) rfl
        change eval (program base) 5 q5 = (q5.setPState (AddWithCarry64 final 1 false).2).setPC (site base 6)
        rw [← same]
        simp [eval, instructions, Program.evalInst, execInstWithSvc, execAddSubImm,
            evalAddSub, q5, q4, q3, q2, q1, State.setPState, State.setPC, State.writeReg,
            State.writeReg64, State.readReg, State.readReg64, RegFile.read, RegFile.write]
    have w6 : Walk base stop [plain base 6] q6 t := by
      apply atStep (i := 6) (show Ready base stop q6 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
      · rfl
      · change (if !(AddWithCarry64 final 1 false).2.z then q6.setPC (q6.pc + 60)
          else q6.advancePC) = t
        rw [sumOneZero]
        by_cases h : final = noFinal
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false, t, guardDest, openFlag, and_self, if_true]
          exact advance base 6 _ rfl
        · simp only [h, decide_false, Bool.not_false, if_true, t, guardDest, openFlag, and_false, if_false]
          exact movePCTarget base 6 21 _ rfl 60 (by decide)
    refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, ?_, rfl⟩
    · simpa only [guardTrace, streamFlagsOffset, streamFinalOffset, if_pos openFlag] using
        ((w012.append w3).append w4).append (w5.append w6)
    · refine ⟨?_, rfl⟩
      intro i h0 h9 h10 h11 h12 h13 h15
      change i ≠ 9#5 at h9
      change i ≠ 10#5 at h10
      change i ≠ 15#5 at h15
      simp [t, q6, q5, q4, q3, q2, q1, State.setPC, State.setPState,
        State.writeReg64, RegFile.write, RegFile.read, h9, h10, h15]
  · let t := q3.setPC (site base (guardDest flags final))
    have w3 : Walk base stop [plain base 3] q3 t := by
      apply atStep (i := 3) (show Ready base stop q3 from ⟨ready.loaded, ready.live, ready.apart⟩) (by decide) rfl
      · rfl
      · change (if !(tstFlags (flags &&& receiveDone)).z then q3.setPC (q3.pc + 72)
          else q3.advancePC) = t
        have bit : (flags &&& receiveDone == 0) = false := by simpa using openFlag
        simp only [tstFlags, bit, Bool.not_false, if_true, t, guardDest, openFlag, false_and, if_false]
        exact movePCTarget base 3 21 _ rfl 72 (by decide)
    refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, ?_, rfl⟩
    · simpa only [guardTrace, streamFlagsOffset, if_neg openFlag] using w012.append w3
    · refine ⟨?_, rfl⟩
      intro i h0 h9 h10 h11 h12 h13 h15
      change i ≠ 9#5 at h9
      change i ≠ 10#5 at h10
      change i ≠ 15#5 at h15
      simp [t, q3, q2, q1, State.setPC, State.setPState,
        State.writeReg64, RegFile.write, RegFile.read, h9, h15]

end Quic.StreamCredit.ARM64

import Expected.QuicMayElicitARM64Exit
import Proofs.QuicMayElicitARM64Prefix

namespace Quic.MayElicit.ARM64Frame

open Arm64
open Quic.RingFree.ARM64 (CountedSteps)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def loaded (s : State) : State :=
  (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp + 56))).advancePC

private def combined (s : State) : State :=
  ((loaded s).writeReg64 (.gpr 9) (exitWord s)).advancePC

private def stored (s : State) : State :=
  ((combined s).setMem (exitMemory s)).advancePC

private def statusSet (s : State) : State :=
  ((stored s).writeReg64 .x0 0).advancePC

private def restored (s : State) : State :=
  let frame := ((statusSet s).writeReg64 .sp (s.sp + 64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
  (frame.writeReg64 .lr (s.mem.read64 (s.sp + 8))).advancePC

private def finished (s : State) : State :=
  (restored s).setPC (s.mem.read64 (s.sp + 8))

private theorem sameCell64 (m : Memory) (p a x : Word)
    (apart : ∀ j, j < 8 → a ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p x).cells a = m.cells a := by
  have zero : a ≠ p := by simpa using apart 0 (by decide)
  simp [Memory.write64, Memory.write8, zero, apart 1 (by decide), apart 2 (by decide),
    apart 3 (by decide), apart 4 (by decide), apart 5 (by decide), apart 6 (by decide), apart 7 (by decide)]

private theorem sameCanRead (m : Memory) (p a x : Word) (n : Nat)
    (apart : ∀ i j, i < n → j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p x).canRead a n = m.canRead a n := by
  have perms (a : Word) (n : Nat) :
      (m.write64 p x).allPerm (·.r) a n = m.allPerm (·.r) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm, samePerm64, ih]
  have lazy (a : Word) (n : Nat)
      (sep : ∀ i j, i < n → j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
      (m.write64 p x).allNoLazyFree a n = m.allNoLazyFree a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have head := sameCell64 m p a x (fun j hj => by simpa using sep 0 j (by omega) hj)
      have rest := ih (a + 1#64) (fun i j hi hj => by
        change a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i ≠ _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact sep (1 + i) j (by omega) hj)
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, head, rest]
  simp only [Memory.canRead, perms, lazy a n apart]

theorem sameRead64 (m : Memory) (p a x : Word)
    (apart : ∀ i j, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p x).read64 a = m.read64 a := by
  have each (i : Nat) (hi : i < 8) :
      (m.write64 p x).cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i) :=
    sameCell64 m p _ x (fun j hj => apart i j hi hj)
  have zero : (m.write64 p x).cells a = m.cells a := by simpa using each 0 (by decide)
  simp only [Memory.read64, Memory.read8, BitVec.add_zero, zero]
  rw [show (m.write64 p x).cells (a + 1#64) = m.cells (a + 1#64) from each 1 (by decide),
      show (m.write64 p x).cells (a + 2#64) = m.cells (a + 2#64) from each 2 (by decide),
      show (m.write64 p x).cells (a + 3#64) = m.cells (a + 3#64) from each 3 (by decide),
      show (m.write64 p x).cells (a + 4#64) = m.cells (a + 4#64) from each 4 (by decide),
      show (m.write64 p x).cells (a + 5#64) = m.cells (a + 5#64) from each 5 (by decide),
      show (m.write64 p x).cells (a + 6#64) = m.cells (a + 6#64) from each 6 (by decide),
      show (m.write64 p x).cells (a + 7#64) = m.cells (a + 7#64) from each 7 (by decide)]

private theorem oldFrame {base : Word} {s : State} (e : ExitEntry base s) (off : Nat)
    (bound : off + 8 ≤ 16) :
    (exitMemory s).read64 (s.sp + BitVec.ofNat 64 off) = s.mem.read64 (s.sp + BitVec.ofNat 64 off) := by
  apply sameRead64
  intro i j hi hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (e.frameSeparate j (off + i) hj (by omega))

private theorem decodeExit (i : Fin 6) : decode words[32 + i.val]! = some exitInsts[i.val]! := by
  have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases i with ⟨i, hi⟩
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide +kernel

private theorem fetchExit {base : Word} {s : State} (e : ExitEntry base s) (i : Fin 6) (written : Bool) :
    (program base).fetchMem (if written then exitMemory s else s.mem)
      (base + 128 + BitVec.ofNat 64 (4 * i.val)) = some exitInsts[i.val]! := by
  obtain ⟨aligned, exec, image⟩ := e.image i
  have stable : (exitMemory s).read32 (base + 128 + BitVec.ofNat 64 (4 * i.val)) =
      s.mem.read32 (base + 128 + BitVec.ofNat 64 (4 * i.val)) := by
    apply sameRead32
    intro a b ha hb
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Ne.symm (e.codeSeparate b (4 * i.val + a) hb (by omega))
  have allowed : (exitMemory s).canExec (base + 128 + BitVec.ofNat 64 (4 * i.val)) 4 = true :=
    (sameCanExec _ _ _ _ _).trans exec
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  cases written <;> simpa only [Bool.false_eq_true, if_false, if_true, aligned, exec, image, stable,
    allowed, Bool.not_true, ne_eq, not_true_eq_false] using decodeExit i

private theorem loadEffect {base : Word} {s : State} (e : ExitEntry base s) :
    (program base).evalInst exitInsts[0]! s = loaded s := by
  change (if !s.spAligned then _ else _) = _
  rw [e.aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canRead (s.sp + 56) 8) then _ else _) = _
  rw [e.ringReadable]
  rfl

private theorem andEffect (base : Word) (s : State) :
    (program base).evalInst exitInsts[1]! (loaded s) = combined s := by
  simp [Program.evalInst, exitInsts, execInstWithSvc, combined, loaded, exitWord, reg, State.readReg,
    State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, shiftVal, shift64, State.advancePC, State.setPC]

private theorem storeEffect {base : Word} {s : State} (e : ExitEntry base s) :
    (program base).evalInst exitInsts[2]! (combined s) = stored s := by
  have permit : (combined s).mem.canWrite ((combined s).readReg64 (.gpr 4) + 0) 8 = true := by
    simpa [combined, loaded, State.advancePC, State.setPC, reg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using e.outputWritable
  change (if !((combined s).mem.canWrite ((combined s).readReg64 (.gpr 4) + 0) 8) then _ else _) = _
  rw [permit]
  simp [stored, combined, loaded, exitMemory, State.setMem, State.advancePC, State.setPC, reg,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Memory.writeSized]

private theorem restoreEffect {base : Word} {s : State} (e : ExitEntry base s) :
    (program base).evalInst exitInsts[4]! (statusSet s) = restored s := by
  have align : (statusSet s).spAligned = true := e.aligned
  change (if !(statusSet s).spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !((exitMemory s).canRead s.sp 8 && (exitMemory s).canRead (s.sp + 8) 8)
      then _ else _) = _
  have permits (off : Nat) (bound : off + 8 ≤ 16) :
      (exitMemory s).canRead (s.sp + BitVec.ofNat 64 off) 8 =
        s.mem.canRead (s.sp + BitVec.ofNat 64 off) 8 := by
    apply sameCanRead
    intro i j hi hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Ne.symm (e.frameSeparate j (off+i) hj (by omega))
  have readFrame : (exitMemory s).canRead s.sp 8 = true := by
    simpa using (permits 0 (by decide)).trans (show s.mem.canRead (s.sp + 0) 8 = true by simpa using e.frameReadable)
  have readReturn : (exitMemory s).canRead (s.sp + 8) 8 = true :=
    (permits 8 (by decide)).trans e.returnReadable
  rw [readFrame, readReturn]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  have frame : (exitMemory s).read64 s.sp = s.mem.read64 s.sp := by simpa using oldFrame e 0 (by decide)
  have ret : (exitMemory s).read64 (s.sp + 8) = s.mem.read64 (s.sp + 8) := oldFrame e 8 (by decide)
  change (((((statusSet s).writeReg64 .sp (s.sp + 64)).writeReg64 (.gpr 29)
    ((exitMemory s).read64 s.sp)).writeReg64 .lr ((exitMemory s).read64 (s.sp + 8)))).advancePC = _
  rw [frame, ret]
  rfl

private theorem fetchedStep {base : Word} {s t : State} {i : Instr}
    (running : s.status = .Running) (fetch : (program base).fetchMem s.mem s.pc = some i)
    (effect : (program base).evalInst i s = t) : Retired base i s t :=
  ⟨effect ▸ Step.exec running fetch, fetch⟩

private theorem path {base : Word} {s : State} (e : ExitEntry base s) :
    Retired base exitInsts[0]! s (loaded s) ∧
    Retired base exitInsts[1]! (loaded s) (combined s) ∧
    Retired base exitInsts[2]! (combined s) (stored s) ∧
    Retired base exitInsts[3]! (stored s) (statusSet s) ∧
    Retired base exitInsts[4]! (statusSet s) (restored s) ∧
    Retired base exitInsts[5]! (restored s) (finished s) := by
  have f0 : (program base).fetchMem s.mem s.pc = some exitInsts[0]! := by
    rw [e.pc]
    simpa using fetchExit e ⟨0, by decide⟩ false
  have f1 : (program base).fetchMem (loaded s).mem (loaded s).pc = some exitInsts[1]! := by
    simpa [loaded, State.advancePC, State.setPC, State.writeReg64, e.pc] using fetchExit e ⟨1, by decide⟩ false
  have f2 : (program base).fetchMem (combined s).mem (combined s).pc = some exitInsts[2]! := by
    simpa [combined, loaded, State.advancePC, State.setPC, State.writeReg64, e.pc, BitVec.add_assoc]
      using fetchExit e ⟨2, by decide⟩ false
  have f3 : (program base).fetchMem (stored s).mem (stored s).pc = some exitInsts[3]! := by
    simpa [stored, combined, loaded, State.setMem, State.advancePC, State.setPC, State.writeReg64,
      e.pc, BitVec.add_assoc] using fetchExit e ⟨3, by decide⟩ true
  have f4 : (program base).fetchMem (statusSet s).mem (statusSet s).pc = some exitInsts[4]! := by
    simpa [statusSet, stored, combined, loaded, State.setMem, State.advancePC, State.setPC, State.writeReg64,
      e.pc, BitVec.add_assoc] using fetchExit e ⟨4, by decide⟩ true
  have f5 : (program base).fetchMem (restored s).mem (restored s).pc = some exitInsts[5]! := by
    simpa [restored, statusSet, stored, combined, loaded, State.setMem, State.advancePC, State.setPC, State.writeReg64,
      e.pc, BitVec.add_assoc] using fetchExit e ⟨5, by decide⟩ true
  have effect3 : (program base).evalInst exitInsts[3]! (stored s) = statusSet s := rfl
  have effect5 : (program base).evalInst exitInsts[5]! (restored s) = finished s := rfl
  exact ⟨fetchedStep e.running f0 (loadEffect e), fetchedStep e.running f1 (andEffect base s),
      fetchedStep e.running f2 (storeEffect e), fetchedStep e.running f3 effect3,
      fetchedStep e.running f4 (restoreEffect e), fetchedStep e.running f5 effect5⟩

theorem fetched_exit : ExitExpected := by
  intro base s e
  obtain ⟨a, b, c, d, f, g⟩ := path e
  refine ⟨finished s, ?_, e.running, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact .next a.1 <| .next b.1 <| .next c.1 <| .next d.1 <| .next f.1 <| .next g.1 <| .zero _
  all_goals simp [finished, restored, statusSet, stored, combined, loaded, reg, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, State.setMem]

open Resources

theorem exit_trace {base : Word} {s initial : State} (e : ExitEntry base s)
    (ring : Word) (sp : s.sp = frameBase initial) (out : reg s 4 = reg initial 4) :
    ∃ t, Logged base s (expectedBlock (gateKey initial base ring) (armSuffix.drop 25)) t := by
  obtain ⟨a, b, c, d, f, g⟩ := path e
  have log := Logged.next a <| Logged.next b <| Logged.next c <| Logged.next d <|
    Logged.next f <| Logged.next g <| Logged.done _
  refine ⟨finished s, ?_⟩
  simp [reg, State.readReg64, RegFile.read] at out
  simpa [observeGate, exitInsts, reg, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, loaded, combined, stored, statusSet, restored, State.advancePC, State.setPC,
    State.setMem, BitVec.add_assoc, e.pc, sp, out, expectedBlock, gateKey, armSuffix,
    Row.spans, Span.event, rd, wr] using log

end Quic.MayElicit.ARM64Frame

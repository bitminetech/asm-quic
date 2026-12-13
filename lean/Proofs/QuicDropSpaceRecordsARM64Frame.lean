import Proofs.QuicDropSpaceRecordsARM64Callees
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.DropSpaceRecords.ARM64

open Arm64
open Quic.CloseTimer.ARM64 (stableImage subApart write64_canWrite)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i < an, ∀ j < bn, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

def savedPair (s : State) (address : Word) (first second : BitVec 5) : Memory :=
  (s.mem.write64 address (reg s first)).write64 (address + 8) (reg s second)

theorem savePairEval (s : State) (first second : BitVec 5) (offset : Word)
    (aligned : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + offset) 8 = true)
    (hi : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    program.evalInst (.stp .W64 (.gpr first) (.gpr second) (.Offset .sp offset)) s =
      (s.setMem (savedPair s (s.sp + offset) first second)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8)
    then _ else _) = _
  rw [lo, hi]
  rfl

theorem savedPairStable (s : State) (base p : Word) (first second : BitVec 5)
    (image : ImageAt base s.mem body) (separate : Apart base (4 * body.length) p 16) :
    ImageAt base (savedPair s p first second) body := by
  have lo : Apart base (4 * body.length) p 8 := by
    intro i hi j hj
    exact separate i hi j (by omega)
  have hi : Apart base (4 * body.length) (p + 8) 8 := by
    intro i hi j hj
    have dis := separate i hi (8 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using dis
  exact stableImage (stableImage image lo) hi

theorem savePairFetched (base : Word) (s : State) (i : Fin body.length)
    (first second : BitVec 5) (offset : Word)
    (opcode : code i.val = .stp .W64 (.gpr first) (.gpr second) (.Offset .sp offset))
    (pc : s.pc = addr base i.val) (running : s.status = .Running)
    (aligned : s.spAligned = true) (image : ImageAt base s.mem body)
    (lo : s.mem.canWrite (s.sp + offset) 8 = true)
    (hi : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    Fetched s [.fetch (addr base i.val), .write (s.sp + offset) 16]
      ((s.setMem (savedPair s (s.sp + offset) first second)).setPC (addr base (i.val + 1))) := by
  have e : program.evalInst (code i.val) s =
      (s.setMem (savedPair s (s.sp + offset) first second)).setPC (addr base (i.val + 1)) := by
    rw [opcode, savePairEval _ _ _ _ aligned lo hi]
    simp only [State.advancePC, State.setMem, State.setPC, pc]
    have next : addr base i.val + 4#64 = addr base (i.val + 1) := nextAddr base i.val
    rw [next]
  have run := stepAt i pc running image e
  simpa only [opcode, observe, pc, show s.readReg64 .sp = s.sp from rfl] using run

def frame (s : State) : Word := s.sp - 112#64

def allocateState (base : Word) (s : State) : State :=
  (((s.setMem (savedPair s (frame s) 29 30)).writeReg64 .sp (frame s)).setPC (addr base 1))

theorem allocateFetched (base : Word) (s : State)
    (pc : s.pc = addr base 0) (running : s.status = .Running)
    (aligned : s.spAligned = true) (image : ImageAt base s.mem body)
    (lo : s.mem.canWrite (frame s) 8 = true)
    (hi : s.mem.canWrite (frame s + 8) 8 = true) :
    Fetched s [.fetch (addr base 0), .write (frame s) 16] (allocateState base s) := by
  let alloc := Instr.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-112#64))
  have opcode : code 0 = alloc := by decide +kernel
  have eval : program.evalInst alloc s =
      ((s.setMem (savedPair s (frame s) 29 30)).writeReg64 .sp (frame s)).advancePC := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + (-112#64)) 8 && s.mem.canWrite (s.sp + (-112#64) + 8) 8)
      then _ else _) = _
    simp only [← BitVec.sub_eq_add_neg]
    change (if !(s.mem.canWrite (frame s) 8 && s.mem.canWrite (frame s + 8) 8) then _ else _) = _
    rw [lo, hi]
    rfl
  have effect : program.evalInst (code 0) s = allocateState base s := by
    rw [opcode, eval]
    simp [allocateState, State.advancePC, State.setMem, State.writeReg64, State.setPC, pc, addr]
  have run := stepAt ⟨0, by decide⟩ pc running image effect
  change Fetched s (observe s (code 0)) (allocateState base s) at run
  have address : s.readReg64 .sp + (-112#64) = frame s := by
    change s.sp + (-112#64) = s.sp - 112#64
    rw [← BitVec.sub_eq_add_neg]
  rw [opcode] at run
  change Fetched s [.fetch s.pc, .write (s.readReg64 .sp + (-112#64)) 16]
    (allocateState base s) at run
  rw [pc, address] at run
  exact run

def framePointerState (base : Word) (s : State) : State :=
  (set s 29 s.sp).setPC (addr base 2)

theorem framePointerFetched (base : Word) (s : State)
    (pc : s.pc = addr base 1) (running : s.status = .Running)
    (image : ImageAt base s.mem body) :
    Fetched s [.fetch (addr base 1)] (framePointerState base s) := by
  let mov := Instr.addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  have opcode : code 1 = mov := by decide +kernel
  have eval : program.evalInst (code 1) s = framePointerState base s := by
    rw [opcode]
    change (set s 29 (AddWithCarry64 s.sp 0 false).1).advancePC = _
    rw [Quic.RecordAt.ARM64.noCarryAdd]
    simp [framePointerState, set, State.writeReg64, State.advancePC, State.setPC, pc, addr,
      BitVec.add_assoc]
  have run := stepAt ⟨1, by decide⟩ pc running image eval
  change Fetched s (observe s (code 1)) (framePointerState base s) at run
  rw [opcode] at run
  simpa only [observe, pc, mov] using run

def pairOffset (n : Nat) : Word := BitVec.ofNat 64 (16 + 16 * n)
def pairFirst (n : Nat) : BitVec 5 := BitVec.ofNat 5 (19 + 2 * n)
def pairSecond (n : Nat) : BitVec 5 := BitVec.ofNat 5 (20 + 2 * n)

def saveState (base : Word) (s : State) : Nat → State
  | 0 => s
  | n + 1 =>
    let prior := saveState base s n
    (prior.setMem (savedPair prior (prior.sp + pairOffset n)
      (pairFirst n) (pairSecond n))).setPC (addr base (2 + n + 1))

def saveEvents (base sp : Word) : Nat → List Event
  | 0 => []
  | n + 1 => saveEvents base sp n ++ [.fetch (addr base (2 + n)),
    .write (sp + pairOffset n) 16]

theorem pairDecode (n : Nat) (valid : n < 5) :
    code (2 + n) = .stp .W64 (.gpr (pairFirst n)) (.gpr (pairSecond n))
      (.Offset .sp (pairOffset n)) := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem savePairsFetched (base : Word) (s : State)
    (pc : s.pc = addr base 2) (running : s.status = .Running)
    (aligned : s.spAligned = true) (image : ImageAt base s.mem body)
    (separate : ∀ n < 5, Apart base (4 * body.length) (s.sp + pairOffset n) 16)
    (lo : ∀ n < 5, s.mem.canWrite (s.sp + pairOffset n) 8 = true)
    (hi : ∀ n < 5, s.mem.canWrite (s.sp + pairOffset n + 8) 8 = true)
    (n : Nat) (limit : n ≤ 5) :
    let t := saveState base s n
    Fetched s (saveEvents base s.sp n) t ∧ t.pc = addr base (2 + n) ∧
    t.sp = s.sp ∧ t.status = .Running ∧ t.regs = s.regs ∧ t.vregs = s.vregs ∧
    ImageAt base t.mem body ∧ (∀ off, t.mem.canWrite off 8 = s.mem.canWrite off 8) := by
  induction n with
  | zero => exact ⟨.done s, pc, rfl, running, rfl, rfl, image, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨past, atLoop, stack, live, regs, vector, text, write⟩ := ih (by omega)
    let prior := saveState base s n
    let opcode : Fin body.length := ⟨2 + n, by
      have length : body.length = 63 := by decide +kernel
      omega⟩
    have usable (nBound : n < 5) : prior.mem.canWrite (prior.sp + pairOffset n) 8 = true := by
      rw [write, stack]
      exact lo n nBound
    have usableHi (nBound : n < 5) : prior.mem.canWrite (prior.sp + pairOffset n + 8) 8 = true := by
      rw [write, stack]
      exact hi n nBound
    have run := savePairFetched base prior opcode (pairFirst n) (pairSecond n) (pairOffset n)
      (pairDecode n (by omega)) atLoop live (by
        change (prior.sp &&& 15#64 == 0#64) = true
        rw [stack]; exact aligned) text (usable (by omega)) (usableHi (by omega))
    have last : ImageAt base (saveState base s (n + 1)).mem body :=
      savedPairStable prior base (prior.sp + pairOffset n) (pairFirst n) (pairSecond n)
        text (by rw [stack]; exact separate n (by omega))
    have execution := past.append run
    have expectedEvents : saveEvents base s.sp n ++ [.fetch (addr base opcode.val),
        .write (prior.sp + pairOffset n) 16] = saveEvents base s.sp (n + 1) := by
      rw [stack]
      rfl
    rw [expectedEvents] at execution
    refine ⟨execution, rfl, stack, live, regs, vector, last, ?_⟩
    intro off
    simp only [saveState, State.setPC, State.setMem, savedPair, write64_canWrite]
    exact write off

end Quic.DropSpaceRecords.ARM64

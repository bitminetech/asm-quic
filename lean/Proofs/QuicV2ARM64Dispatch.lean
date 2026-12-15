import Requirements.QuicV2ARM64Dispatch
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem fetchedAt {base : Word} {s q t u : State} {event : Quic.Vget.TraceEvent}
    {events : List Quic.Vget.TraceEvent} (e : DispatchEntry base s) (i : Fin words.length)
    {instruction : Instr} (decodeWord : decode words[i.val] = some instruction)
    (memory : q.mem = s.mem) (running : q.status = .Running)
    (pc : q.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observeReturn q instruction = event)
    (step : (program base).evalInst instruction q = t)
    (tail : FetchedReturn (program base) t events u) :
    FetchedReturn (program base) q (event :: events) u := by
  rw [← seen]
  apply FetchedReturn.next running ?_ step tail
  obtain ⟨aligned, executable, word⟩ := e.image i
  rw [memory, pc]
  simp only [program, Program.fetchMem, aligned, executable, word, decodeWord, Bool.not_true]
  rfl

@[simp] private theorem reg_mem (s : State) (r : BitVec 5) (w : Word) : (s.writeReg64 (.gpr r) w).mem = s.mem := by simp [State.writeReg64]
@[simp] private theorem reg_pc (s : State) (r : BitVec 5) (w : Word) : (s.writeReg64 (.gpr r) w).pc = s.pc := by simp [State.writeReg64]
@[simp] private theorem reg_sp (s : State) (r : BitVec 5) (w : Word) : (s.writeReg64 (.gpr r) w).sp = s.sp := by simp [State.writeReg64]
@[simp] private theorem reg_status (s : State) (r : BitVec 5) (w : Word) : (s.writeReg64 (.gpr r) w).status = s.status := by simp [State.writeReg64]
@[simp] private theorem reg_pstate (s : State) (r : BitVec 5) (w : Word) : (s.writeReg64 (.gpr r) w).pstate = s.pstate := by simp [State.writeReg64]
@[simp] private theorem next_mem (s : State) : (s.advancePC).mem = s.mem := rfl
@[simp] private theorem next_pc (s : State) : (s.advancePC).pc = s.pc + 4 := rfl
@[simp] private theorem next_sp (s : State) : (s.advancePC).sp = s.sp := rfl
@[simp] private theorem next_status (s : State) : (s.advancePC).status = s.status := rfl
@[simp] private theorem next_pstate (s : State) : (s.advancePC).pstate = s.pstate := rfl
@[simp] private theorem next_read (s : State) (r : BitVec 5) :
    (s.advancePC).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl
@[simp] private theorem setpc_mem (s : State) (p : Word) : (s.setPC p).mem = s.mem := rfl
@[simp] private theorem setpc_pc (s : State) (p : Word) : (s.setPC p).pc = p := rfl
@[simp] private theorem setpc_sp (s : State) (p : Word) : (s.setPC p).sp = s.sp := rfl
@[simp] private theorem setpc_status (s : State) (p : Word) : (s.setPC p).status = s.status := rfl
@[simp] private theorem setpc_pstate (s : State) (p : Word) : (s.setPC p).pstate = s.pstate := rfl
@[simp] private theorem setpc_read (s : State) (p : Word) (r : BitVec 5) :
    (s.setPC p).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl
@[simp] private theorem reg_read (s : State) (r d : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr d) v).readReg64 (.gpr r) =
      if r = d ∧ r ≠ 31#5 then v else s.readReg64 (.gpr r) := by
  by_cases hz : d = 31#5
  · by_cases hr : r = 31#5 <;> simp_all [State.writeReg64, State.readReg64]
  · by_cases hr : r = 31#5 <;> simp_all [State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

@[simp] private theorem read_stack (s : State) : s.readReg64 .sp = s.sp := rfl

private theorem splitReg (s : State) (r : BitVec 5) (valid : r ≠ 31#5) :
    s.regs.read r = s.readReg64 (.gpr r) := by simp [State.readReg64, valid]

private theorem narrowReg (s : State) (r : Reg) (v : Word) :
    s.writeReg .W64 r v = s.writeReg64 r v := rfl

private theorem loadOffsetPair (base : Word) (s : State) (off : Word) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      ((s.writeReg64 a (s.mem.read64 (s.sp + off))).writeReg64 b
        (s.mem.read64 (s.sp + off + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

@[simp] private theorem flagsPC (s : State) (p : PState) : (s.setPState p).pc = s.pc := rfl
@[simp] private theorem flagsSP (s : State) (p : PState) : (s.setPState p).sp = s.sp := rfl
@[simp] private theorem flagsMem (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
@[simp] private theorem flagsStatus (s : State) (p : PState) : (s.setPState p).status = s.status := rfl
@[simp] private theorem flagsReg (s : State) (p : PState) (r : BitVec 5) :
    (s.setPState p).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

theorem dispatch_fetched : DispatchExpected := by
  intro base s e
  let s1 := s.advancePC
  let s2 := ((s1.writeReg64 (.gpr 9) (firstWidth s)).writeReg64 (.gpr 22) (firstResult s)).advancePC
  let s3 := (s2.writeReg64 (.gpr 0) (secondCursor s)).advancePC
  let s4 := (s3.writeReg64 (.gpr 1) (wireEnd s)).advancePC
  let s5 := (s4.setPState (Quic.Vget.ARM64.compareFlags (secondCursor s) (wireEnd s))).advancePC
  let done := s5.setPC (if (secondCursor s).toNat < (wireEnd s).toNat then base + 76 else base + 164)
  have step1 : (program base).evalInst (.cbz .W64 true (.gpr 0) 148) s = s1 := by
    have ok : s.readReg64 (.gpr 0#5) = 0#64 := e.successful
    simp [program, Program.evalInst, execInstWithSvc, s1, State.readReg, splitReg, ok]
  have step2 : (program base).evalInst (.ldp .W64 false (.gpr 9) (.gpr 22) (.Offset .sp 112)) s1 = s2 := by
    rw [loadOffsetPair base s1 112 (.gpr 9) (.gpr 22) e.stackAligned e.width
      (by simpa [s1, BitVec.add_assoc] using e.value)]
    simp [firstWidth, firstResult, s2, s1, BitVec.add_assoc]
  have step3 : (program base).evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 9) .LSL 0) s2 = s3 := by
    simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, addCarry,
      narrowReg, splitReg, State.readReg, s2, s1, s3, secondCursor]
  have step4 : (program base).evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) s3 = s4 := by
    have sourceRegister : s3.readReg64 (.gpr 20#5) = wireEnd s := by simp [wireEnd, s3, s2, s1]
    simp [program, Program.evalInst, execInstWithSvc, shiftVal, shift64, narrowReg, evalLogical,
      splitReg, State.readReg, sourceRegister, s4, show s3.readReg64 .xzr = 0#64 by rfl]
  have step5 : (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 1) .LSL 0) s4 = s5 := by
    have cursor : s4.readReg64 (.gpr 0#5) = secondCursor s := by simp [s4, s3, s2, s1]
    have ending : s4.readReg64 (.gpr 1#5) = wireEnd s := by simp [s4, s3, s2, s1]
    have discard (v : Word) : s4.writeReg .W64 .xzr v = s4 := rfl
    simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      splitReg, State.readReg, discard, Quic.Vget.ARM64.compareFlags, cursor, ending, s5]
  have step6 : (program base).evalInst (.bCond .CS 92) s5 = done := by
    have atBranch : s5.pc = base + 72#64 := by simp [s5, s4, s3, s2, s1, e.pc, BitVec.add_assoc]
    have flags : s5.pstate = Quic.Vget.ARM64.compareFlags (secondCursor s) (wireEnd s) := rfl
    have fallthrough : s5.advancePC = s5.setPC (s5.pc + 4#64) := rfl
    change (if s5.pstate.c then s5.setPC (s5.pc + 92#64) else s5.advancePC) = done
    rw [flags, Quic.Vget.ARM64.compareCarry, fallthrough, atBranch]
    by_cases h : (secondCursor s).toNat < (wireEnd s).toNat
    · have no : ¬ (wireEnd s).toNat ≤ (secondCursor s).toNat := Nat.not_le.mpr h
      simp [no, h, done, BitVec.add_assoc]
    · have yes : (wireEnd s).toNat ≤ (secondCursor s).toNat := Nat.le_of_not_gt h
      simp [yes, h, done, BitVec.add_assoc]
  refine ⟨done, rfl, ?_, rfl, e.running, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold dispatchTrace
    refine fetchedAt (q := s) (t := s1) e ⟨13, by decide⟩ (by decide +kernel) rfl e.running e.pc
      (by simp [observeReturn, Quic.Vget.ARM64.observeStep, e.pc]) step1 ?_
    refine fetchedAt (q := s1) (t := s2) e ⟨14, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_ step2 ?_
    · simp [s1, e.pc, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, s1, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s2) (t := s3) e ⟨15, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_ step3 ?_
    · simp [s2, s1, e.pc, BitVec.add_assoc]
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s2, s1, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s3) (t := s4) e ⟨16, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_ step4 ?_
    · simp [s3, s2, s1, e.pc, BitVec.add_assoc]
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s3, s2, s1, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s4) (t := s5) e ⟨17, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_ step5 ?_
    · simp [s4, s3, s2, s1, e.pc, BitVec.add_assoc]
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s4, s3, s2, s1, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s5) (t := done) e ⟨18, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_ step6 (.done done)
    · simp [s5, s4, s3, s2, s1, e.pc, BitVec.add_assoc]
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s5, s4, s3, s2, s1, e.pc, BitVec.add_assoc]
  · simp [done, s5, s4, s3, s2, s1]
  · simp [done, s5, s4, s3, s2, s1]
  · simp [done, s5, s4, s3, s2, s1]
  · intro r hi skip
    have skip0 : r ≠ 0#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (0#5).toNat) hi
    have skip1 : r ≠ 1#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (1#5).toNat) hi
    have skip9 : r ≠ 9#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (9#5).toNat) hi
    have skip22 : r ≠ 22#5 := skip
    simp [done, s5, s4, s3, s2, s1, skip0, skip1, skip9, skip22]

#print axioms dispatch_fetched

end Quic.V2.ARM64

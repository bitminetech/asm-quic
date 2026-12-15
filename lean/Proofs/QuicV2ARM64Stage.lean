import Requirements.QuicV2ARM64Stage
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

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
@[simp] private theorem setmem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] private theorem setmem_pc (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] private theorem setmem_sp (s : State) (m : Memory) : (s.setMem m).sp = s.sp := rfl
@[simp] private theorem setmem_status (s : State) (m : Memory) : (s.setMem m).status = s.status := rfl
@[simp] private theorem setmem_pstate (s : State) (m : Memory) : (s.setMem m).pstate = s.pstate := rfl
@[simp] private theorem setmem_read (s : State) (m : Memory) (r : BitVec 5) :
    (s.setMem m).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl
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

private def SameCode (base : Word) (m n : Memory) :=
  ∀ k < 4 * words.length, m.cells (base + BitVec.ofNat 64 k) = n.cells (base + BitVec.ofNat 64 k)

private theorem fetchedAt {base : Word} {s q t u : State} {event : Quic.Vget.TraceEvent}
    {events : List Quic.Vget.TraceEvent} (e : StageEntry base s) (i : Fin words.length)
    {instruction : Instr} (dec : decode words[i.val] = some instruction)
    (code : SameCode base q.mem s.mem) (running : q.status = .Running)
    (pc : q.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observeReturn q instruction = event)
    (step : (program base).evalInst instruction q = t)
    (tail : FetchedReturn (program base) t events u) :
    FetchedReturn (program base) q (event :: events) u := by
  rw [← seen]
  apply FetchedReturn.next running ?_ step tail
  obtain ⟨aligned, executable, word⟩ := e.image i
  let p := base + BitVec.ofNat 64 (4 * i.val)
  have cells (k : Nat) (hk : k < 4) :
      q.mem.cells (p + BitVec.ofNat 64 k) = s.mem.cells (p + BitVec.ofNat 64 k) := by
    have hi := i.isLt
    simpa [p, BitVec.add_assoc, ← BitVec.ofNat_add] using code (4 * i.val + k) (by omega)
  obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll p 4 cells
  have exec : q.mem.canExec p 4 = true := by simpa only [Memory.canExec, perm] using executable
  have read : q.mem.read32 p = words[i.val] := by
    simpa only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)] using word
  rw [pc]
  simp only [program, Program.fetchMem, aligned, exec, read, dec, Bool.not_true, p]
  rfl

@[simp] private theorem flagsPC (s : State) (p : PState) : (s.setPState p).pc = s.pc := rfl
@[simp] private theorem flagsSP (s : State) (p : PState) : (s.setPState p).sp = s.sp := rfl
@[simp] private theorem flagsMem (s : State) (p : PState) : (s.setPState p).mem = s.mem := rfl
@[simp] private theorem flagsStatus (s : State) (p : PState) : (s.setPState p).status = s.status := rfl
@[simp] private theorem flagsReg (s : State) (p : PState) (r : BitVec 5) :
    (s.setPState p).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem permByte (m : Memory) (a p : Word) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases h : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, h]
    | some c =>
      cases c with
      | mk permission byte =>
        cases permission <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.perm, Memory.write8, h]

private theorem permWord (m : Memory) (a p : Word) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permByte]

private theorem writeWord (m : Memory) (a p : Word) (v : Word) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  unfold Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, permWord, ih]

private theorem subCarry (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem sameAfterStore {base address : Word} {m entry : Memory}
    (same : SameCode base m entry) (apart : Quic.Vget.Apart base (4 * words.length) address 8)
    (value : Word) : SameCode base (m.write64 address value) entry := by
  intro k hk
  rw [← same k hk]
  exact Quic.Vget.ARM64.stableCell m address _ value (apart k hk)

private theorem storeStack (base : Word) (s : State) (r : BitVec 5) (off : Word)
    (aligned : s.spAligned = true) (allowed : s.mem.canWrite (s.sp + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr r) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr r)))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8) then _ else _) = _
  rw [allowed]
  rfl

private theorem compareLS (a b : Word) :
    ConditionHolds .LS (Quic.Vget.ARM64.compareFlags a b) = decide (a.toNat ≤ b.toNat) := by
  have zero : (Quic.Vget.ARM64.compareFlags a b).z = ((a - b) == 0#64) := by
    change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
    rw [subCarry]
  have eq : (a - b == 0#64) = decide (a.toNat = b.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have moved := congrArg (· + b) h
      change a - b + b = 0#64 + b at moved
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at moved
      exact congrArg BitVec.toNat moved
    · intro h
      rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]
  simp only [ConditionHolds, Quic.Vget.ARM64.compareCarry, zero, eq]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem stage_fetched : StageExpected := by
  intro base s e
  let written := s.mem.write64 (s.sp + 128#64) (copySource s)
  let s1 := (s.setMem written).advancePC
  let s2 := (s1.writeReg64 (.gpr 3) (secondRemaining s)).advancePC
  let s3 := (s2.setPState (Quic.Vget.ARM64.compareFlags (secondRemaining s) 8)).advancePC
  let s4 := (s3.writeReg64 (.gpr 4) 8).advancePC
  let s5 := (s4.writeReg64 (.gpr 3) (boundedCount s)).advancePC
  let s6 := (s5.setMem (stageMemory s)).advancePC
  let s7 := (s6.writeReg64 (.gpr 4) (s.sp + 96)).advancePC
  let s8 := (s7.writeReg64 (.gpr 5) 0).advancePC
  have step1 : (program base).evalInst (.str .X64 (.gpr 0) (.Offset .sp 128)) s = s1 :=
    storeStack base s 0 128 e.stackAligned e.cursorWrite
  have step2 : (program base).evalInst (.addSubShift .W64 .SUB (.gpr 3) (.gpr 1) (.gpr 0) .LSL 0) s1 = s2 := by
    simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, subCarry,
      narrowReg, splitReg, State.readReg, s2, s1, secondRemaining]
  have step3 : (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 8 false) s2 = s3 := by
    have value : s2.readReg64 (.gpr 3#5) = secondRemaining s := by simp [s2]
    have discard (v : Word) : s2.writeReg .W64 .xzr v = s2 := rfl
    simp [program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      splitReg, State.readReg, discard, Quic.Vget.ARM64.compareFlags, value, s3]
  have step4 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 8 0) s3 = s4 := rfl
  have step5 : (program base).evalInst (.condSelect .W64 .CSEL (.gpr 3) (.gpr 3) (.gpr 4) .LS) s4 = s5 := by
    have flags : s4.pstate = Quic.Vget.ARM64.compareFlags (secondRemaining s) 8#64 := rfl
    have raw : s4.readReg64 (.gpr 3#5) = secondRemaining s := by simp [s4, s3, s2]
    have max : s4.readReg64 (.gpr 4#5) = 8#64 := by simp [s4]
    simp [program, Program.evalInst, execInstWithSvc, narrowReg, splitReg, State.readReg,
      flags, raw, max, compareLS, boundedCount, s5]
  have step6 : (program base).evalInst (.str .X64 (.gpr 3) (.Offset .sp 104)) s5 = s6 := by
    have granted : s5.mem.canWrite (s5.sp + 104#64) 8 = true := by
      change written.canWrite (s.sp + 104#64) 8 = true
      rw [show written.canWrite (s.sp + 104#64) 8 = s.mem.canWrite (s.sp + 104#64) 8 from writeWord _ _ _ _ _]
      exact e.countWrite
    rw [storeStack base s5 3 104 e.stackAligned granted]
    have value : s5.readReg64 (.gpr 3#5) = boundedCount s := by simp [s5]
    change (s5.setMem (written.write64 (s.sp + 104#64) (s5.readReg64 (.gpr 3#5)))).advancePC = s6
    rw [value]
    rfl
  have step7 : (program base).evalInst (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) s6 = s7 := by
    simp [program, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, narrowReg,
      evalAddSub, addCarry, s7, s6, s5, s4, s3, s2, s1]
  have step8 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 5) 0 0) s7 = s8 := rfl
  have initial : SameCode base s.mem s.mem := fun _ _ => rfl
  have code1 : SameCode base written s.mem :=
    sameAfterStore initial e.cursorSeparate (copySource s)
  have code6 : SameCode base (stageMemory s) s.mem :=
    sameAfterStore code1 e.countSeparate (boundedCount s)
  have nonzero : 0 < (secondRemaining s).toNat := by
    unfold secondRemaining
    have bounded : s.readReg64 (.gpr 0) ≤ s.readReg64 (.gpr 1) :=
      BitVec.le_def.mpr (Nat.le_of_lt e.nonempty)
    rw [BitVec.toNat_sub_of_le bounded]
    exact Nat.sub_pos_of_lt e.nonempty
  refine ⟨s8, rfl, ?_, ?_, e.running, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stageTrace
    refine fetchedAt (q := s) (t := s1) e ⟨19, by decide⟩ (by decide +kernel) initial e.running
      (by simp [e.pc]) ?_ step1 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, e.pc]
    refine fetchedAt (q := s1) (t := s2) e ⟨20, by decide⟩ (by decide +kernel) code1 e.running
      (by simp [s1, e.pc, BitVec.add_assoc]) ?_ step2 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s2) (t := s3) e ⟨21, by decide⟩ (by decide +kernel) code1 e.running
      (by simp [s1, s2, e.pc, BitVec.add_assoc]) ?_ step3 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s3) (t := s4) e ⟨22, by decide⟩ (by decide +kernel) code1 e.running
      (by simp [s1, s2, s3, e.pc, BitVec.add_assoc]) ?_ step4 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, s3, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s4) (t := s5) e ⟨23, by decide⟩ (by decide +kernel) code1 e.running
      (by simp [s1, s2, s3, s4, e.pc, BitVec.add_assoc]) ?_ step5 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, s3, s4, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s5) (t := s6) e ⟨24, by decide⟩ (by decide +kernel) code1 e.running
      (by simp [s1, s2, s3, s4, s5, e.pc, BitVec.add_assoc]) ?_ step6 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, s3, s4, s5, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s6) (t := s7) e ⟨25, by decide⟩ (by decide +kernel) code6 e.running
      (by simp [s1, s2, s3, s4, s5, s6, e.pc, BitVec.add_assoc]) ?_ step7 ?_
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, s3, s4, s5, s6, e.pc, BitVec.add_assoc]
    refine fetchedAt (q := s7) (t := s8) e ⟨26, by decide⟩ (by decide +kernel) code6 e.running
      (by simp [s1, s2, s3, s4, s5, s6, s7, e.pc, BitVec.add_assoc]) ?_ step8 (.done s8)
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, MemWidth.bytes, s1, s2, s3, s4, s5, s6, s7, e.pc, BitVec.add_assoc]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, e.pc, BitVec.add_assoc]
  · simp [copySource, s8, s7, s6, s5, s4, s3, s2, s1]
  · simp [copyDestination, s8, s7, s6, s5, s4, s3, s2, s1]
  · simp [copyCount, s8, s7, s6, s5]
  · simp [copyIndex, s8]
  · simp [copyCount, s8, s7, s6, s5, boundedCount, apply_ite BitVec.toNat]
    split <;> omega
  · simp [copyCount, s8, s7, s6, s5, boundedCount, apply_ite BitVec.toNat]
    split <;> omega
  · intro r hi
    have skip3 : r ≠ 3#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (3#5).toNat) hi
    have skip4 : r ≠ 4#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (4#5).toNat) hi
    have skip5 : r ≠ 5#5 := by
      intro h
      subst r
      exact (by decide : ¬ 19 ≤ (5#5).toNat) hi
    simp [s8, s7, s6, s5, s4, s3, s2, s1, skip3, skip4, skip5]

#print axioms stage_fetched

end Quic.V2.ARM64

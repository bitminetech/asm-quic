import Models.QuicStreamFindARM64
import Proofs.QuicStreamFindReference
import Proofs.QuicRd8ARM64

namespace Quic.StreamFind.ARM64

open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem image_matches : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image .linuxArm := by
  decide +kernel

private theorem add64 (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

structure LoopContext where
  state : Word
  table : Word
  id : Word
  output : Word
  link : Word
  memory : Memory
  stack : Word
  saved : List Word
  ambient : State

def loopContext (s : State) : LoopContext :=
  ⟨s.readReg64 (.gpr 0), s.readReg64 (.gpr 4), s.readReg64 (.gpr 2), s.readReg64 (.gpr 3),
    s.readReg64 (.gpr 30), s.mem, s.sp, saved s, ambient s⟩

def slot (base : Word) (s : State) : State :=
  executeAt base 7 (executeAt base 6 s)

theorem slot_address (base : Word) (s : State) (stride : s.readReg64 (.gpr 6) = 352) :
    let t := slot base s
    t.readReg64 (.gpr 5) = StreamAt.result (s.readReg64 (.gpr 4)) (s.readReg64 (.gpr 5)) ∧
    t.readReg64 (.gpr 7) =
      s.readReg64 (.gpr 0) + StreamAt.result (s.readReg64 (.gpr 4)) (s.readReg64 (.gpr 5)) ∧
    t.pc = s.pc + 8 ∧ loopContext t = loopContext s ∧ t.status = s.status ∧
    t.readReg64 (.gpr 6) = s.readReg64 (.gpr 6) := by
  let indexed := s.readReg64 (.gpr 5)
  let table := s.readReg64 (.gpr 4)
  let offset := StreamAt.result table indexed
  let scaled := (s.writeReg64 (.gpr 5) offset).advancePC
  have madd : executeAt base 6 s = scaled := by
    change (program base).evalInst (.dataProc3 .W64 .MADD (.gpr 5) (.gpr 5) (.gpr 6) (.gpr 4)) s = _
    simp [Program.evalInst, execInstWithSvc, scaled, offset, table, indexed, stride]
    have multiplier : s.readReg64 (.gpr 6#5) = 352#64 := stride
    rw [multiplier, BitVec.add_comm]
    change (s.writeReg64 (.gpr 5) (indexed * 352 + table)).advancePC =
      (s.writeReg64 (.gpr 5) offset).advancePC
    rw [offset_eq]
  have address : executeAt base 7 scaled =
      (scaled.writeReg64 (.gpr 7) (s.readReg64 (.gpr 0) + offset)).advancePC := by
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 0) (.gpr 5) .LSL 0) scaled = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, scaled, add64,
      State.readReg, State.readReg64, State.writeReg64, State.writeReg, State.advancePC,
      RegFile.read, RegFile.write]
  unfold slot
  rw [madd, address]
  simp [scaled, loopContext, saved, ambient, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, BitVec.add_assoc, offset, table, indexed]

theorem sentinel_check (base : Word) (s : State) :
    let t := executeAt base 5 (executeAt base 4 s)
    t.pc = (if s.readReg64 (.gpr 5) = noneWord then s.pc + 36 else s.pc + 8) ∧
      loopContext t = loopContext s ∧ t.status = s.status ∧
      t.readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
      t.readReg64 (.gpr 6) = s.readReg64 (.gpr 6) := by
  let checked := executeAt base 4 s
  have zero : ConditionHolds .EQ checked.pstate = decide (s.readReg64 (.gpr 5) = noneWord) := by
    change ((AddWithCarry64 (s.readReg64 (.gpr 5)) 1 false).1 == 0#64) = _
    rw [add64]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, noneWord]
    bv_omega
  change let t := executeAt base 5 checked; _
  have branch : executeAt base 5 checked =
    checked.setPC (if ConditionHolds .EQ checked.pstate then checked.pc + 32 else checked.pc + 4) := by
      change (if ConditionHolds .EQ checked.pstate then checked.setPC (checked.pc + 32) else checked.advancePC) = _
      by_cases condition : ConditionHolds .EQ checked.pstate <;>
        simp [condition, State.advancePC, State.setPC]
  rw [branch, zero]
  change (if decide (s.readReg64 (.gpr 5) = noneWord) then
      checked.pc + 32#64 else checked.pc + 4#64) =
    (if s.readReg64 (.gpr 5) = noneWord then s.pc + 36 else s.pc + 8) ∧ _
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  have pc : checked.pc = s.pc + 4#64 := rfl
  rw [pc, BitVec.add_assoc, BitVec.add_assoc]
  by_cases hit : s.readReg64 (.gpr 5) = noneWord <;> simp only [hit, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

private theorem branchMinus (pc : Word) : pc + 4#64 + (-32#64) = pc - 28 := by bv_omega

theorem follow_next (base : Word) (s : State)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 7) + 24) 8 = true) :
    executeAt base 12 (executeAt base 11 s) =
      (s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 7) + 24))).setPC (s.pc - 28) := by
  have load : executeAt base 11 s =
      (s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 7) + 24))).advancePC :=
    Quic.Rd8.ARM64.wordLoad base s 5 7 24 allowed
  have jump (t : State) : executeAt base 12 t = t.setPC (t.pc + (-32#64)) := rfl
  rw [load, jump]
  let t := s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 7) + 24))
  change t.advancePC.setPC (t.advancePC.pc + (-32#64)) = t.setPC (s.pc - 28)
  have next : t.advancePC.pc = s.pc + 4#64 := rfl
  rw [next, branchMinus]
  rfl

private theorem sub64 (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm, BitVec.toNat_not,
    BitVec.toNat_sub]
  omega

def checkID (base : Word) (s : State) : State :=
  executeAt base 10 (executeAt base 9 (executeAt base 8 s))

theorem id_check (base : Word) (s : State)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 7) + 32) 8 = true) :
    let t := checkID base s
    t.pc = (if s.mem.read64 (s.readReg64 (.gpr 7) + 32) = s.readReg64 (.gpr 2)
      then s.pc + 20#64 else s.pc + 12#64) ∧
    loopContext t = loopContext s ∧ t.status = s.status ∧
    t.readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
    t.readReg64 (.gpr 6) = s.readReg64 (.gpr 6) ∧
    t.readReg64 (.gpr 7) = s.readReg64 (.gpr 7) := by
  let found := s.mem.read64 (s.readReg64 (.gpr 7) + 32)
  let loaded := (s.writeReg64 (.gpr 8) found).advancePC
  have load : executeAt base 8 s = loaded := Quic.Rd8.ARM64.wordLoad base s 8 7 32 allowed
  unfold checkID
  rw [load]
  let compared := executeAt base 9 loaded
  have branch : executeAt base 10 compared =
    compared.setPC (if ConditionHolds .EQ compared.pstate then compared.pc + 12 else compared.pc + 4) := by
      change (if ConditionHolds .EQ compared.pstate then compared.setPC (compared.pc + 12) else compared.advancePC) = _
      by_cases condition : ConditionHolds .EQ compared.pstate <;>
        simp [condition, State.advancePC, State.setPC]
  have zero : ConditionHolds .EQ compared.pstate = decide (found = s.readReg64 (.gpr 2)) := by
    change ConditionHolds .EQ ((program base).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) loaded).pstate = _
    simp only [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, Nat.zero_mod, if_true, BitVec.shiftLeft_zero]
    change ((AddWithCarry64 (loaded.readReg64 (.gpr 8)) (~~~ (loaded.readReg64 (.gpr 2))) true).1 == 0#64) = _
    rw [sub64]
    have r8 : loaded.readReg64 (.gpr 8) = found := by
      simp [loaded, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
    have r2 : loaded.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) := rfl
    rw [r8, r2]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  rw [branch, zero]
  change (if decide (found = s.readReg64 (.gpr 2)) then compared.pc + 12#64 else compared.pc + 4#64) =
    (if found = s.readReg64 (.gpr 2) then s.pc + 20#64 else s.pc + 12#64) ∧ _
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  have pc : compared.pc = s.pc + 4#64 + 4#64 := rfl
  rw [pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  by_cases hit : found = s.readReg64 (.gpr 2) <;> simp only [hit, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, BitVec.add_assoc] <;> rfl

def loadInputs (base : Word) (s : State) : State :=
  executeAt base 3 (executeAt base 2 (executeAt base 1 (executeAt base 0 s)))

theorem initial_words (base : Word) (s : State)
    (tableOK : s.mem.canRead (s.readReg64 (.gpr 0) + 928) 8 = true)
    (headOK : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true)
    (idOK : s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true) :
    let table := s.mem.read64 (s.readReg64 (.gpr 0) + 928)
    let index := s.mem.read64 (s.readReg64 (.gpr 1))
    let query := s.mem.read64 (s.readReg64 (.gpr 2))
    let t := loadInputs base s
    loopContext t = {loopContext s with table := table, id := query} ∧
      t.status = s.status ∧ t.pc = s.pc + 16#64 ∧ t.readReg64 (.gpr 5) = index ∧
      t.readReg64 (.gpr 6) = 352 := by
  let table := s.mem.read64 (s.readReg64 (.gpr 0) + 928)
  let index := s.mem.read64 (s.readReg64 (.gpr 1))
  let query := s.mem.read64 (s.readReg64 (.gpr 2))
  let m := (s.writeReg64 (.gpr 4) table).advancePC
  let h := (m.writeReg64 (.gpr 5) index).advancePC
  let q := (h.writeReg64 (.gpr 2) query).advancePC
  have one : executeAt base 0 s = m := Quic.Rd8.ARM64.wordLoad base s 4 0 928 tableOK
  have two : executeAt base 1 m = h := by
    have permitted : m.mem.canRead (m.readReg64 (.gpr 1) + 0) 8 = true := by simpa using headOK
    simpa [h, index] using Quic.Rd8.ARM64.wordLoad base m 5 1 0 permitted
  have three : executeAt base 2 h = q := by
    have permitted : h.mem.canRead (h.readReg64 (.gpr 2) + 0) 8 = true := by simpa using idOK
    simpa [q, query] using Quic.Rd8.ARM64.wordLoad base h 2 2 0 permitted
  have four : executeAt base 3 q = (q.writeReg64 (.gpr 6) 352).advancePC := rfl
  unfold loadInputs
  rw [one, two, three, four]
  simp [loopContext, saved, ambient, m, h, q, table, index, query, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC, State.setPC, BitVec.add_assoc]

def returnResult (base : Word) (s : State) : State :=
  executeAt base 15 (executeAt base 14 (executeAt base 13 s))

theorem output_return (base : Word) (s : State)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr 3)) 8 = true) :
    let t := returnResult base s
    t.readReg64 (.gpr 0) = 0 ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.pc = s.readReg64 (.gpr 30) ∧ saved t = saved s ∧ ambient t = ambient s ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 5)) := by
  have writable : s.mem.canWrite (s.readReg64 (.gpr 3) + 0) 8 = true := by simpa using allowed
  have store : executeAt base 13 s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 5)))).advancePC := by
    simpa using Quic.Rd8.ARM64.wordStore base s 5 3 0 writable
  unfold returnResult
  rw [store]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Quic.StreamFind.ARM64

import Requirements.QuicV2ARM64Reject

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem fetchedAt {base : Word} {s q t u : State} {event : Quic.Vget.TraceEvent}
    {events : List Quic.Vget.TraceEvent} (e : RejectEntry base s) (i : Fin words.length)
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

private def loadPair (s : State) (a b : BitVec 5) (off : Word) : State :=
  let p := s.sp + off
  ((s.writeReg64 (.gpr a) (s.mem.read64 p)).writeReg64 (.gpr b) (s.mem.read64 (p + 8))).advancePC

@[simp] private theorem pairPC (s : State) (a b : BitVec 5) (off : Word) :
    (loadPair s a b off).pc = s.pc + 4 := rfl

@[simp] private theorem pairSP (s : State) (a b : BitVec 5) (off : Word) :
    (loadPair s a b off).sp = s.sp := rfl

@[simp] private theorem pairMemory (s : State) (a b : BitVec 5) (off : Word) :
    (loadPair s a b off).mem = s.mem := rfl

@[simp] private theorem pairStatus (s : State) (a b : BitVec 5) (off : Word) :
    (loadPair s a b off).status = s.status := rfl

@[simp] private theorem pairRead (s : State) (a b r : BitVec 5) (off : Word) :
    (loadPair s a b off).readReg64 (.gpr r) =
      if r = 31 then 0 else if r = b then s.mem.read64 (s.sp + off + 8)
      else if r = a then s.mem.read64 (s.sp + off)
      else s.readReg64 (.gpr r) := by
  by_cases hz : r = 31
  · simp [loadPair, State.readReg64, hz]
  · by_cases ha : a = 31 <;> by_cases hb : b = 31 <;>
      simp_all [loadPair, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

@[simp] private theorem pcMem (s : State) (pc : Word) : (s.setPC pc).mem = s.mem := rfl

@[simp] private theorem pcSP (s : State) (pc : Word) : (s.setPC pc).sp = s.sp := rfl

private theorem readWithSP (s : State) (r : BitVec 5) (sp : Word) :
    (s.writeReg64 .sp sp).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem readWithPC (s : State) (r : BitVec 5) (pc : Word) :
    (s.setPC pc).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem loadOffset (base : Word) (s : State) (off : Word) (a b : BitVec 5)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) s =
      loadPair s a b off := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

private theorem loadLast (base : Word) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 144)) s =
      (loadPair s 29 30 0).writeReg64 .sp (s.sp + 144) := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  simp [loadPair, State.writeReg64, State.advancePC, State.readReg64, State.readReg, State.writeReg,
    Memory.readSized]

theorem reject_fetched : RejectExpected := by
  intro base s e
  let s1 := s.setPC (base + 200)
  let s2 := loadPair s1 27 28 80
  let s3 := loadPair s2 25 26 64
  let s4 := loadPair s3 23 24 48
  let s5 := loadPair s4 21 22 32
  let s6 := loadPair s5 19 20 16
  let s7 := (loadPair s6 29 30 0).writeReg64 .sp (s.sp + 144)
  let done := s7.setPC (s.mem.read64 (s.sp + 8))
  have branch : (program base).evalInst (.cbz .W64 true (.gpr 0) 148) s = s1 := by
    have value : s.regs.read 0#5 = 2 := e.status
    simp [program, Program.evalInst, execInstWithSvc, s1, State.readReg, State.readReg64,
      value, e.pc, BitVec.add_assoc]
  have saved (r : BitVec 5) (off : Word) (h : (r, off) ∈ savedRegisters) :
      s.mem.canRead (s.sp + off) 8 = true := e.saves r off h
  refine ⟨done, ?_, ?_⟩
  · unfold rejectTrace
    refine fetchedAt e ⟨13, by decide⟩ (by decide +kernel) rfl e.running e.pc ?_ branch ?_
    · simp [observeReturn, e.pc]
    refine fetchedAt e ⟨50, by decide⟩ (by decide +kernel) rfl e.running rfl ?_
      (loadOffset base s1 80 27 28 e.stackAligned (saved 27 80 (by decide)) (by simpa [BitVec.add_assoc] using saved 28 88 (by decide))) ?_
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨51, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_
      (loadOffset base s2 64 25 26 e.stackAligned (saved 25 64 (by decide)) (by simpa [BitVec.add_assoc] using saved 26 72 (by decide))) ?_
    · simp [s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨52, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_
      (loadOffset base s3 48 23 24 e.stackAligned (saved 23 48 (by decide)) (by simpa [BitVec.add_assoc] using saved 24 56 (by decide))) ?_
    · simp [s3, s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨53, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_
      (loadOffset base s4 32 21 22 e.stackAligned (saved 21 32 (by decide)) (by simpa [BitVec.add_assoc] using saved 22 40 (by decide))) ?_
    · simp [s4, s3, s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨54, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_
      (loadOffset base s5 16 19 20 e.stackAligned (saved 19 16 (by decide)) (by simpa [BitVec.add_assoc] using saved 20 24 (by decide))) ?_
    · simp [s5, s4, s3, s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨55, by decide⟩ (by decide +kernel) rfl e.running ?_ ?_
      (loadLast base s6 e.stackAligned (by simpa using saved 29 0 (by decide)) (saved 30 8 (by decide))) ?_
    · simp [s6, s5, s4, s3, s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, State.setPC,
        s1, s2, s3, s4, s5, s6, BitVec.add_assoc]
    refine fetchedAt e ⟨56, by decide⟩ (instruction := .ret .lr) (by decide +kernel) rfl e.running ?_ ?_ ?_ (.done done)
    · simp [s7, s6, s5, s4, s3, s2, s1, loadPair, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc]
    · simp [observeReturn, s1, s2, s3, s4, s5, s6, s7, State.writeReg64, State.setPC, BitVec.add_assoc]
    · change s7.setPC (s7.readReg64 (.gpr 30)) = done
      rw [show s7.readReg64 (.gpr 30) = s.mem.read64 (s.sp + 8) by
        simp [s7, s6, s5, s4, s3, s2, s1, readWithSP]]
  · refine ⟨rfl, e.running, rfl, rfl, ?_, ?_⟩
    · simpa [done, s7, s6, s5, s4, s3, s2, s1, readWithSP, readWithPC] using e.status
    · intro r off h
      simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;>
        simp [done, s7, s6, s5, s4, s3, s2, s1, readWithSP, readWithPC, BitVec.add_assoc]

#print axioms reject_fetched

end Quic.V2.ARM64

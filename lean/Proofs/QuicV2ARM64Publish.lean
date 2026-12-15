import Requirements.QuicV2ARM64Publish
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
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
    {events : List Quic.Vget.TraceEvent} (e : PublishEntry base s) (i : Fin words.length)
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

private theorem sameAfterStore (base : Word) (s : State) (e : PublishEntry base s)
    (mem : Memory) (same : SameCode base mem s.mem)
    (off : Nat) (bounded : off ≤ 16) (value : Word) :
    SameCode base (mem.write64 (targetOutput s + BitVec.ofNat 64 off) value) s.mem := by
  intro k hk
  rw [← same k hk]
  apply Quic.Vget.ARM64.stableCell
  intro z hz
  have disjoint := e.separate k hk (off + z) (by omega)
  simpa [Quic.Vget.relativeAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using disjoint

private theorem writableSeparate (m : Memory) (after : Word) (written : Word) (value : Word)
    (apart : Quic.Vget.Apart after 8 written 8) :
    (m.write64 written value).canWrite after 8 = m.canWrite after 8 := by
  have h (i : Nat) (hi : i < 8) :
      (m.write64 written value).cells (after + BitVec.ofNat 64 i) =
        m.cells (after + BitVec.ofNat 64 i) :=
    Quic.Vget.ARM64.stableCell m written _ value (apart i hi)
  exact (Quic.Vget.ARM64.stableAll after 8 h).1 _

private theorem outputOffsets (out : Word) (p q : Nat)
    (hp : p ≤ 16) (hq : q ≤ 16) (far : q + 8 ≤ p ∨ p + 8 ≤ q) :
    Quic.Vget.Apart (out + BitVec.ofNat 64 p) 8 (out + BitVec.ofNat 64 q) 8 := by
  intro i hi j hj eq
  have offsets : BitVec.ofNat 64 (p + i) = BitVec.ofNat 64 (q + j) := by
    have twice := congrArg (· - out) eq
    unfold Quic.Vget.relativeAddress at twice
    have norm (p i : Nat) :
        out + BitVec.ofNat 64 p + BitVec.ofNat 64 i - out = BitVec.ofNat 64 (p + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm out, BitVec.add_sub_cancel]
    exact (norm p i).symm.trans (twice.trans (norm q j))
  have n := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + i < 2^64),
    Nat.mod_eq_of_lt (by omega : q + j < 2^64)] at n
  omega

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

private theorem storeOutput (base : Word) (s : State)
    (left : s.mem.canWrite (targetOutput s) 8 = true)
    (right : s.mem.canWrite (targetOutput s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 22) (.gpr 1) (.Offset (.gpr 21) 0)) s =
      (s.setMem ((s.mem.write64 (targetOutput s) (firstValue s)).write64
        (targetOutput s + 8) (s.readReg64 (.gpr 1)))).advancePC := by
  change s.mem.canWrite (s.regs.read 21#5) 8 = true at left
  change s.mem.canWrite (s.regs.read 21#5 + 8#64) 8 = true at right
  simp [program, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, MemWidth.bytes,
    targetOutput, firstValue, State.readReg64, left, right]

private theorem subCarry (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem publish_fetched : PublishExpected := by
  intro base s e
  let s1 := s.advancePC
  let s2 := ((s1.writeReg64 (.gpr 2) (s.mem.read64 (s.sp + 112))).writeReg64 (.gpr 1) (secondValue s)).advancePC
  let s3 := (s2.writeReg64 (.gpr 0) (s.mem.read64 (s.sp + 128))).advancePC
  let s4 := (s3.writeReg64 (.gpr 0) (nextCursor s)).advancePC
  let s5 := s4.setPC (base + 172)
  let s6 := s5.advancePC
  let s7 := (s6.writeReg64 (.gpr 9) (nextCursor s - originalCursor s)).advancePC
  let partialMemory := (s.mem.write64 (targetOutput s) (firstValue s)).write64
    (targetOutput s + 8) (secondValue s)
  let s8 := (s7.setMem partialMemory).advancePC
  let s9 := (s8.setMem (publishMemory s)).advancePC
  let s10 := (s9.writeReg64 (.gpr 0) 0).advancePC
  let done := s10.setPC (base + 200)
  have st1 : (program base).evalInst (.cbz .W64 true (.gpr 0) 20) s = s1 := by
    have ok : s.readReg64 (.gpr 0#5) = 0#64 := e.successful
    simp [program, Program.evalInst, execInstWithSvc, s1, State.readReg, splitReg, ok]
  have st2 : (program base).evalInst (.ldp .W64 false (.gpr 2) (.gpr 1) (.Offset .sp 112)) s1 = s2 := by
    have aligned : s1.spAligned = true := e.stackAligned
    have lo : s1.mem.canRead (s1.sp + 112#64) 8 = true := e.width
    have hi : s1.mem.canRead (s1.sp + 112#64 + 8#64) 8 = true := by
      simpa [s1, BitVec.add_assoc] using e.value
    rw [loadOffsetPair base s1 112 (.gpr 2) (.gpr 1) aligned lo hi]
    simp [s1, s2, secondValue, BitVec.add_assoc]
  have st3 : (program base).evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 128)) s2 = s3 := by
    have aligned : s2.spAligned = true := e.stackAligned
    have read : s2.mem.canRead (s2.sp + 128#64) 8 = true := e.position
    change (if !s2.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s2.mem.canRead (s2.sp + 128#64) 8) then _ else _) = _
    rw [read]
    rfl
  have st4 : (program base).evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 2) .LSL 0) s3 = s4 := by
    simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, addCarry, narrowReg, splitReg,
      nextCursor, s1, s2, s3, s4, State.readReg,
      RegFile.write]
  have st5 : (program base).evalInst (.b 12) s4 = s5 := by
    change s4.setPC (s4.pc + 12) = s4.setPC (base + 172)
    simp [program, Program.evalInst, execInstWithSvc, s1, s2, s3, s4, s5,
      e.pc, BitVec.add_assoc]
  have st6 : (program base).evalInst (.cbz .W64 false (.gpr 0) 24) s5 = s6 := by
    have cursor : s5.readReg64 (.gpr 0#5) = nextCursor s := by
      simp [s5, s4, splitReg]
    have nonzero : nextCursor s ≠ 0#64 := e.actualCursor
    simp [program, Program.evalInst, execInstWithSvc, s6, State.readReg,
      cursor, nonzero]
  have st7 : (program base).evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 0) (.gpr 19) .LSL 0) s6 = s7 := by
    simp [program, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, subCarry, narrowReg, splitReg,
      originalCursor, s1, s2, s3, s4, s5, s6, s7, State.readReg,
      RegFile.write]
  have st8 : (program base).evalInst (.stp .W64 (.gpr 22) (.gpr 1) (.Offset (.gpr 21) 0)) s7 = s8 := by
    have lo : s7.mem.canWrite (targetOutput s7) 8 = true := by
      simpa [targetOutput, s1, s2, s3, s4, s5, s6, s7,
        RegFile.write] using e.out0
    have hi : s7.mem.canWrite (targetOutput s7 + 8) 8 = true := by
      simpa [targetOutput, s1, s2, s3, s4, s5, s6, s7,
        RegFile.write] using e.out8
    rw [storeOutput base s7 lo hi]
    simp [s8, partialMemory, targetOutput, firstValue, s1, s2, s3, s4, s5, s6, s7,
      RegFile.write]
  have out16 : partialMemory.canWrite (targetOutput s + 16) 8 = true := by
    change ((s.mem.write64 (targetOutput s) (firstValue s)).write64
      (targetOutput s + 8#64) (secondValue s)).canWrite (targetOutput s + 16#64) 8 = true
    have separate8 := outputOffsets (targetOutput s) 16 8 (by decide) (by decide) (by decide)
    have separate0 := outputOffsets (targetOutput s) 16 0 (by decide) (by decide) (by decide)
    rw [writableSeparate _ _ _ _ separate8]
    rw [BitVec.add_zero] at separate0
    rw [writableSeparate _ _ _ _ separate0]
    exact e.out16
  have st9 : (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 16)) s8 = s9 := by
    have allowed : s8.mem.canWrite (s8.readReg64 (.gpr 21) + 16) 8 = true := by
      simpa [targetOutput, s1, s2, s3, s4, s5, s6, s7, s8,
        RegFile.write] using out16
    change (Quic.Vget.ARM64.program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 16)) s8 = s9
    rw [Quic.Vget.ARM64.wordStore base s8 9 21 16 allowed]
    simp [publishMemory, s1, s2, s3, s4, s5, s6, s7, s8, s9, targetOutput, partialMemory,
      RegFile.write]
  have st10 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s9 = s10 := by rfl
  have st11 : (program base).evalInst (.b 8) s10 = done := by
    change s10.setPC (s10.pc + 8) = s10.setPC (base + 200)
    simp [program, Program.evalInst, execInstWithSvc, done, s10, s9, s8, s7, s6, s5,
      BitVec.add_assoc]
  have unchanged : SameCode base s.mem s.mem := fun _ _ => rfl
  have half : SameCode base partialMemory s.mem := by
    have first := sameAfterStore base s e s.mem unchanged 0 (by decide) (firstValue s)
    rw [BitVec.add_zero] at first
    change SameCode base ((s.mem.write64 (targetOutput s) (firstValue s)).write64
      (targetOutput s + 8#64) (secondValue s)) s.mem
    exact sameAfterStore base s e (s.mem.write64 (targetOutput s) (firstValue s))
      first 8 (by decide) (secondValue s)
  have finalMem : SameCode base (publishMemory s) s.mem :=
    sameAfterStore base s e partialMemory half 16 (by decide) _
  refine ⟨done, rfl, ?_, rfl, e.running, rfl, rfl, rfl⟩
  unfold publishTrace
  refine fetchedAt e ⟨36, by decide⟩ (instruction := .cbz .W64 true (.gpr 0) 20)
    (by decide +kernel) unchanged e.running e.pc ?_ st1 ?_
  · simp [e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨37, by decide⟩ (instruction := .ldp .W64 false (.gpr 2) (.gpr 1) (.Offset .sp 112))
    (by decide +kernel) unchanged e.running ?_ ?_ st2 ?_
  · simp [s1, e.pc, BitVec.add_assoc]
  · simp [s1, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨38, by decide⟩ (instruction := .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 128))
    (by decide +kernel) unchanged e.running ?_ ?_ st3 ?_
  · simp [s1, s2, e.pc, BitVec.add_assoc]
  · simp [s1, s2, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨39, by decide⟩ (instruction := .addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 2) .LSL 0)
    (by decide +kernel) unchanged e.running ?_ ?_ st4 ?_
  · simp [s1, s2, s3, e.pc, BitVec.add_assoc]
  · simp [s1, s2, s3, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨40, by decide⟩ (instruction := .b 12)
    (by decide +kernel) unchanged e.running ?_ ?_ st5 ?_
  · simp [s1, s2, s3, s4, e.pc, BitVec.add_assoc]
  · simp [s1, s2, s3, s4, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨43, by decide⟩ (instruction := .cbz .W64 false (.gpr 0) 24)
    (by decide +kernel) unchanged e.running ?_ ?_ st6 ?_
  · simp [s5, e.pc, BitVec.add_assoc]
  · simp [s5, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨44, by decide⟩ (instruction := .addSubShift .W64 .SUB (.gpr 9) (.gpr 0) (.gpr 19) .LSL 0)
    (by decide +kernel) unchanged e.running ?_ ?_ st7 ?_
  · simp [s5, s6, e.pc, BitVec.add_assoc]
  · simp [s5, s6, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨45, by decide⟩ (instruction := .stp .W64 (.gpr 22) (.gpr 1) (.Offset (.gpr 21) 0))
    (by decide +kernel) unchanged e.running ?_ ?_ st8 ?_
  · simp [s5, s6, s7, e.pc, BitVec.add_assoc]
  · simp [s1, s2, s3, s4, s5, s6, s7, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨46, by decide⟩ (instruction := .str .X64 (.gpr 9) (.Offset (.gpr 21) 16))
    (by decide +kernel) half e.running ?_ ?_ st9 ?_
  · simp [s5, s6, s7, s8, e.pc, BitVec.add_assoc]
  · simp [s1, s2, s3, s4, s5, s6, s7, s8, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨47, by decide⟩ (instruction := .moveWide .W64 .MOVZ (.gpr 0) 0 0)
    (by decide +kernel) finalMem e.running ?_ ?_ st10 ?_
  · simp [s5, s6, s7, s8, s9, e.pc, BitVec.add_assoc]
  · simp [s5, s6, s7, s8, s9, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]
  refine fetchedAt e ⟨48, by decide⟩ (instruction := .b 8)
    (by decide +kernel) finalMem e.running ?_ ?_ st11 (.done done)
  · simp [s5, s6, s7, s8, s9, s10, e.pc, BitVec.add_assoc]
  · simp [s5, s6, s7, s8, s9, s10, e.pc, BitVec.add_assoc, observeReturn, Quic.Vget.ARM64.observeStep, evalAddrMode, AddrMode.baseReg,
      MemWidth.bytes, targetOutput, splitReg]

#print axioms publish_fetched

end Quic.V2.ARM64

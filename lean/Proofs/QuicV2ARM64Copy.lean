import Requirements.QuicV2ARM64Copy
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def loopInst : List Instr :=
  [.ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 5) .UXTX 0),
   .str .B8 (.gpr 6) (.RegOffset (.gpr 4) (.gpr 5) .UXTX 0),
   .addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 1 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 3) .LSL 0,
   .bCond .CC (-16)]

theorem copy_decodes :
    ((words.drop 27).take 5).map decode = loopInst.map some := by decide +kernel

theorem storeStable (base : Word) (s : State) (e : CopyEntry base s)
    (value : BitVec 8) (i : Fin words.length) :
    let a := base + BitVec.ofNat 64 (4 * i.val)
    (s.mem.write8 (copyWrite s) value).canExec a 4 = s.mem.canExec a 4 ∧
      (s.mem.write8 (copyWrite s) value).read32 a = s.mem.read32 a := by
  dsimp only
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have stable (j : Nat) (hj : j < 4) :
      (s.mem.write8 (copyWrite s) value).cells (a + BitVec.ofNat 64 j) =
        s.mem.cells (a + BitVec.ofNat 64 j) := by
    have bound : 4 * i.val + j < 4 * words.length := by have := i.isLt; omega
    have neq := e.separate (4 * i.val + j) bound
    simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add, Memory.write8, if_neg neq]
  exact ⟨(Quic.Vget.ARM64.stableAll a 4 stable).1 _, by
    simp only [a, Memory.read32, Memory.read8, stable 0 (by decide), stable 1 (by decide),
      stable 2 (by decide), stable 3 (by decide)]⟩

private theorem fetchedAt {base : Word} {s q t : State} {event : Quic.Vget.TraceEvent}
    {tail : List Quic.Vget.TraceEvent} (entry : CopyEntry base s)
    (i : Fin loopInst.length) (image : q.mem = s.mem ∨ ∃ v, q.mem = s.mem.write8 (copyWrite s) v)
    (run : q.status = .Running) (position : q.pc = base + BitVec.ofNat 64 (108 + 4 * i.val))
    (observation : Quic.Vget.ARM64.observeStep q loopInst[i.val] = event)
    (rest : Quic.Vget.ARM64.Fetched (program base)
      ((program base).evalInst loopInst[i.val] q) tail t) :
    Quic.Vget.ARM64.Fetched (program base) q (event :: tail) t := by
  rw [← observation]
  apply Quic.Vget.ARM64.Fetched.next run ?_ rest
  have hi : i.val < 5 := i.isLt
  have hw : 27 + i.val < words.length := by change 27 + i.val < 57; omega
  let j : Fin words.length := ⟨27 + i.val, hw⟩
  obtain ⟨alignment, permission, stored⟩ := entry.image j
  have bytesAt : decode words[j.val] = some loopInst[i.val] := by
    have extracted := congrArg (fun list : List (Option Instr) => list[i.val]?) copy_decodes
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at extracted
    rw [if_pos hi, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem i.isLt] at extracted
    exact Option.some.inj extracted
  rw [position, show 108 + 4 * i.val = 4 * j.val by dsimp [j]; omega]
  have finish : (program base).fetchMem s.mem (base + BitVec.ofNat 64 (4 * j.val)) =
      some loopInst[i.val] := by
    simp only [program, Program.fetchMem, alignment, permission, stored, bytesAt, Bool.not_true]
    rfl
  rcases image with same | ⟨value, written⟩
  · rw [same]; exact finish
  · obtain ⟨granted, bytes⟩ := storeStable base s entry value j
    rw [written]
    simp only [program, Program.fetchMem, granted, bytes] at finish ⊢
    exact finish

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem copy_iteration_fetched : CopyIterationExpected := by
  intro base s e
  let byte := s.mem.read8 (copyRead s)
  let v := byte.zeroExtend 64
  let inc := copyIndex s + 1
  let s1 := (s.writeReg64 (.gpr 6) v).advancePC
  let s2 := (s1.setMem (s.mem.write8 (copyWrite s) byte)).advancePC
  let s3 := (s2.writeReg64 (.gpr 5) inc).advancePC
  let s4 := (s3.setPState (Quic.Vget.ARM64.compareFlags inc (copyCount s))).advancePC
  let done := if inc.toNat < (copyCount s).toNat then s4.setPC (base + 108)
    else s4.setPC (base + 128)
  have advance : inc.toNat = (copyIndex s).toNat + 1 := by
    have small := e.bounded
    change ((copyIndex s) + 1#64).toNat = _
    rw [BitVec.toNat_add]
    change ((copyIndex s).toNat + 1) % 2^64 = _
    apply Nat.mod_eq_of_lt
    omega
  have load : (program base).evalInst loopInst[0] s = s1 := by
    have allowed := e.permittedLoad
    change s.mem.canRead (s.regs.read 0#5 + s.regs.read 5#5) 1 = true at allowed
    simp [loopInst, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, extendVal, MemWidth.bytes, Memory.readSized, allowed,
      State.readReg64, State.writeReg, State.writeReg64, s1, byte, v, copyRead, copyIndex, copySource]
  have store : (program base).evalInst loopInst[1] s1 = s2 := by
    have allowed := e.permittedStore
    change s.mem.canWrite (s.regs.regs 4#5 + s.regs.regs 5#5) 1 = true at allowed
    simp [loopInst, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, extendVal, MemWidth.bytes, Memory.writeSized, allowed,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setMem,
      s1, s2, byte, v, copyWrite, copyIndex, copyDestination, RegFile.read, RegFile.write]
  have stepInc : (program base).evalInst loopInst[2] s2 = s3 := by
    simp [loopInst, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addCarry,
      s1, s2, s3, inc, copyIndex, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, State.setMem, RegFile.read, RegFile.write]
  have cmp : (program base).evalInst loopInst[3] s3 = s4 := by
    simp [loopInst, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      Quic.Vget.ARM64.compareFlags, s1, s2, s3, s4, copyCount, State.readReg64,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write]
  have branch : (program base).evalInst loopInst[4] s4 = done := by
    have order : ¬ (copyCount s).toNat ≤ inc.toNat ↔ inc.toNat < (copyCount s).toNat := Nat.not_le
    simp [loopInst, Program.evalInst, execInstWithSvc, ConditionHolds, Quic.Vget.ARM64.compareCarry,
      order, s1, s2, s3, s4, done, State.setPState, State.writeReg64, State.advancePC,
      State.setMem, State.setPC, e.pc, BitVec.add_assoc]
  refine ⟨done, by unfold done; split <;> rfl, ?_, ?_⟩
  · unfold copyTrace
    refine fetchedAt e ⟨0, by decide⟩ (.inl rfl) e.running e.pc ?_ ?_
    · simp [Quic.Vget.ARM64.observeStep, loopInst, evalAddrMode, extendVal, MemWidth.bytes,
        copyRead, copySource, copyIndex, e.pc]
    rw [load]
    refine fetchedAt e ⟨1, by decide⟩ (.inl rfl) e.running ?_ ?_ ?_
    · simp [s1, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, loopInst, evalAddrMode, extendVal, MemWidth.bytes,
        copyWrite, copyDestination, copyIndex, s1, State.advancePC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc]
    rw [store]
    refine fetchedAt e ⟨2, by decide⟩ (.inr ⟨byte, rfl⟩) e.running ?_ ?_ ?_
    · simp [s1, s2, State.advancePC, State.writeReg64, State.setMem, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, loopInst, s1, s2, State.advancePC,
        State.writeReg64, State.setMem, e.pc, BitVec.add_assoc]
    rw [stepInc]
    refine fetchedAt e ⟨3, by decide⟩ (.inr ⟨byte, rfl⟩) e.running ?_ ?_ ?_
    · simp [s1, s2, s3, State.advancePC, State.writeReg64, State.setMem, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, loopInst, s1, s2, s3, State.advancePC,
        State.writeReg64, State.setMem, e.pc, BitVec.add_assoc]
    rw [cmp]
    refine fetchedAt e ⟨4, by decide⟩ (.inr ⟨byte, rfl⟩) e.running ?_ ?_ ?_
    · simp [s1, s2, s3, s4, State.advancePC, State.writeReg64, State.setPState, State.setMem, e.pc, BitVec.add_assoc]
    · simp [Quic.Vget.ARM64.observeStep, loopInst, s1, s2, s3, s4, State.advancePC,
        State.writeReg64, State.setPState, State.setMem, e.pc, BitVec.add_assoc]
    rw [branch]
    exact .done done
  · by_cases h : inc.toNat < (copyCount s).toNat
    · unfold done
      rw [if_pos h, ← advance, if_pos h]
      simp [ s1, s2, s3, s4, copySource, copyDestination, copyCount, copyIndex,
      State.setPC, State.writeReg64, State.readReg64, State.setMem, State.setPState, State.advancePC,
        RegFile.read, RegFile.write, e.running, inc, byte]
    · unfold done
      rw [if_neg h, ← advance, if_neg h]
      simp [s1, s2, s3, s4, copySource, copyDestination, copyCount, copyIndex,
        State.setPC, State.writeReg64, State.readReg64, State.setMem, State.setPState, State.advancePC,
        RegFile.read, RegFile.write, e.running, inc, byte]

#print axioms copy_iteration_fetched

end Quic.V2.ARM64

import Proofs.QuicCvPutARM64Steps

namespace Quic.CvPut.ARM64

open Arm64 Quic.Baseline

def CoreFrame (s t : CPU) : Prop :=
  (∀ r : BitVec 5, 7 < r.toNat → t.regs.read r = s.regs.read r) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

theorem CoreFrame.refl (s : CPU) : CoreFrame s s := by
  exact ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem CoreFrame.trans {s t u : CPU} (a : CoreFrame s t) (b : CoreFrame t u) :
    CoreFrame s u := by
  refine ⟨fun r h => (b.1 r h).trans (a.1 r h), ?_⟩
  have same := congrArg
    (fun x : CPU => {x with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact same.trans a.2

def byteTrace (base src dst : Word) : List Access :=
  [readEvent base 50 src 1, writeEvent base 51 dst 1, plain base 52, plain base 53]

def afterByte (base : Word) (s : CPU) : CPU :=
  let byte := s.mem.read8 (reg s 1)
  let loaded := (s.writeReg64 (g 1) (reg s 1 + 1)).writeReg64 (g 3) (byte.zeroExtend 64)
  let stored := (loaded.setMem (s.mem.write8 (reg s 2) byte)).writeReg64 (g 2) (reg s 2 + 1)
  let counted := (stored.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)
  counted.setPC (site base (if reg s 4 = 1 then 54 else 50))

theorem byteStep
    (pc : s.pc = site base 50)
    (away : ∀ i < 58, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (reg s 1) 1 = true) (write : s.mem.canWrite (reg s 2) 1 = true)
    (apart : ∀ j < 232, reg s 2 ≠ atOffset base j) :
    Segment base resume s (byteTrace base (reg s 1) (reg s 2)) (afterByte base s) := by
  let byte := s.mem.read8 (reg s 1)
  let a := ((s.writeReg64 (g 1) (reg s 1 + 1)).writeReg64 (g 3) (byte.zeroExtend 64)).setPC (site base 51)
  let b := ((a.setMem (s.mem.write8 (reg s 2) byte)).writeReg64 (g 2) (reg s 2 + 1)).setPC (site base 52)
  let c := ((b.setPState (compareFlags (reg s 4) 1)).writeReg64 (g 4) (reg s 4 - 1)).setPC (site base 53)
  have readReg : s.mem.canRead (s.regs.read 1#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 2#5) 1 = true := write
  have load : (program base).evalInst instructions[50] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, readReg, byte, a,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, pc, pcAdvance]
  have store : (program base).evalInst instructions[51] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, writeReg, byte, a, b,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, pcAdvance]
  have subOne (x : Word) :
      (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := subCarry x 1
  have decrease : (program base).evalInst instructions[52] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, subOne, evalAddSub, State.readReg,
      a, b, c, compareFlags, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 53 + (-12#64) = site base 50 := by
    change base + 212#64 + (-12#64) = base + 200#64
    bv_omega
  have branch : (program base).evalInst instructions[53] c = afterByte base s := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, c, afterByte, b, a,
      State.setPC, State.setPState, State.writeReg64, State.advancePC, State.setMem,
      byte, compareZero, pcAdvance]
    by_cases last : reg s 4#5 = 1#64
    · rw [if_pos last, if_pos last]
    · rw [if_neg last, if_neg last]
      have target : site base 53 + 18446744073709551604#64 = site base 50 := jump
      rw [target]
  have imgAfter : Image base b.mem := preserveImage img apart byte
  unfold byteTrace
  apply advance ⟨50, by decide⟩ pc (away 50 (by decide)) live img load ?_
  · apply advance (s := a) ⟨51, by decide⟩ rfl (away 51 (by decide)) live img store ?_
    · apply advance (s := b) ⟨52, by decide⟩ rfl (away 52 (by decide)) live imgAfter decrease rfl
      apply advance (s := c) ⟨53, by decide⟩ rfl (away 53 (by decide)) live imgAfter branch rfl
      exact .atEnd _
    · simp [observe, instructions, evalAddrMode, a, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, writeEvent]
  · simp [observe, instructions, evalAddrMode, pc, readEvent]


end Quic.CvPut.ARM64

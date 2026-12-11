import Proofs.QuicCidPutARM64Setup

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address Inside)
open Quic.Put24.Contract (Load)

def chunkValue (s : State) : BitVec 64 := (s.mem.read8 (s.readReg64 .x0)).setWidth 64

def chunkMemory (s : State) : Memory := s.mem.write8 (s.readReg64 .x2) (s.mem.read8 (s.readReg64 .x0))

def chunkAfter (base : BitVec 64) (s : State) : State :=
  (((((s.writeReg64 .x0 (address (s.readReg64 .x0) 1)).writeReg64 .x4 (chunkValue s)).setMem
    (chunkMemory s)).writeReg64 .x2 (address (s.readReg64 .x2) 1)).writeReg64 .x3
      (s.readReg64 .x3 - 1)).setPC (site base 6)

set_option linter.unusedSimpArgs false in
theorem chunk (base : BitVec 64) (s : State)
    (pc : s.pc = site base 6) (img : HasImage base s.mem) (live : s.status = .Running)
    (nonzero : s.readReg64 .x3 ≠ 0)
    (read : s.mem.canRead (s.readReg64 .x0) 1 = true)
    (write : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (apart : ∀ j, j < 52 → s.readReg64 .x2 ≠ address base j) :
    Executes base
      [⟨site base 6, 4, none, none⟩,
       ⟨site base 7, 4, some (s.readReg64 .x0, 1), none⟩,
       ⟨site base 8, 4, none, some (s.readReg64 .x2, 1)⟩,
       ⟨site base 9, 4, none, none⟩,
       ⟨site base 10, 4, none, none⟩] s (chunkAfter base s) := by
  let b := s.setPC (site base 7)
  let c := ((b.writeReg64 .x0 (address (s.readReg64 .x0) 1)).writeReg64 .x4 (chunkValue s)).setPC (site base 8)
  let d := ((c.setMem (chunkMemory s)).writeReg64 .x2 (address (s.readReg64 .x2) 1)).setPC (site base 9)
  let e := (d.writeReg64 .x3 (s.readReg64 .x3 - 1)).setPC (site base 10)
  have skip : (program base).evalInst instructions[6] s = b := by
    change s.readReg .W64 .x3 ≠ 0 at nonzero
    simp [instructions, Program.evalInst, execInstWithSvc, nonzero,
      State.readReg, State.advancePC, State.setPC, pc, pcAdvance, b]
    intro h
    exact (nonzero h).elim
  have readReg : s.mem.canRead (s.regs.read 0#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 2#5) 1 = true := write
  have load : (program base).evalInst instructions[7] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, readReg, address, chunkValue,
      b, c, State.readReg64, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC, pcAdvance]
  have store : (program base).evalInst instructions[8] c = d := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.writeSized, writeReg, address, chunkMemory, chunkValue,
      b, c, d, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have subOne (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 :=
    Quic.Copy.ARM64.subCarry x 1
  have decrease : (program base).evalInst instructions[9] d = e := by
    simp [instructions, Program.evalInst, execInstWithSvc, subOne, evalAddSub, State.readReg,
      b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 10 + (-16#64) = site base 6 := by
    change base + 40#64 + (-16#64) = base + 24#64
    bv_omega
  have back : (program base).evalInst instructions[10] e = chunkAfter base s := by
    change e.setPC (site base 10 + (-16#64)) = _
    rw [jump]
    rfl
  have imgAfter : HasImage base d.mem := preserveImage img apart _
  apply stepAt base s b _ ⟨6, by decide⟩ img live pc skip _ _ (by simp [observation, instructions, pc])
  apply stepAt base b c _ ⟨7, by decide⟩ img live rfl load _ _ (by simp [observation, instructions, evalAddrMode, b, State.setPC, State.readReg64])
  apply stepAt base c d _ ⟨8, by decide⟩ img live rfl store _ _ ?_
  · apply stepAt base d e _ ⟨9, by decide⟩ imgAfter live rfl decrease _ _ rfl
    apply stepAt base e _ _ ⟨10, by decide⟩ imgAfter live rfl back _ _ rfl
    exact .stop _
  · simp [observation, instructions, evalAddrMode, b, c, address,
      State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem returnSteps (base : BitVec 64) (s : State)
    (pc : s.pc = site base 6) (img : HasImage base s.mem) (live : s.status = .Running)
    (zero : s.readReg64 .x3 = 0) :
    Executes base [⟨site base 6, 4, none, none⟩, ⟨site base 11, 4, none, none⟩,
      ⟨site base 12, 4, none, none⟩] s ((s.writeReg64 .x0 0).setPC (s.readReg64 .lr)) := by
  let a := s.setPC (site base 11)
  let b := (a.writeReg64 .x0 0).setPC (site base 12)
  have z : s.readReg .W64 .x3 = 0 := zero
  have jump : site base 6 + 20#64 = site base 11 := by
    change base + 24#64 + 20#64 = base + 44#64
    bv_omega
  have branch : (program base).evalInst instructions[6] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, z, pc, jump]
  have status : (program base).evalInst instructions[11] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, pcAdvance]
  have ret : (program base).evalInst instructions[12] b = (s.writeReg64 .x0 0).setPC (s.readReg64 .lr) := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, b, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  apply stepAt base s a _ ⟨6, by decide⟩ img live pc branch _ _ (by simp [observation, instructions, pc])
  apply stepAt base a b _ ⟨11, by decide⟩ img live rfl status _ _ rfl
  apply stepAt base b _ _ ⟨12, by decide⟩ img live rfl ret _ _ rfl
  exact .stop _

theorem chunkRegisters (base : BitVec 64) (s : State) :
    (chunkAfter base s).readReg64 .x0 = address (s.readReg64 .x0) 1 ∧
    (chunkAfter base s).readReg64 .x2 = address (s.readReg64 .x2) 1 ∧
    (chunkAfter base s).readReg64 .x3 = s.readReg64 .x3 - 1 := by
  simp [chunkAfter, State.setPC, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem chunkFrame (base : BitVec 64) (s : State) (r : BitVec 5)
    (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5) (h4 : r ≠ 4#5) :
    (chunkAfter base s).regs.regs r = s.regs.regs r := by
  simp [chunkAfter, State.setPC, State.setMem, State.writeReg64, RegFile.write, h0, h2, h3, h4]

end Quic.CidPut.ARM64

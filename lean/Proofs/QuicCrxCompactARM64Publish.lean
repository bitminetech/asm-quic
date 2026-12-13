import Proofs.QuicCrxCompactARM64Copy

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def publishTrace (base space : Word) : List Observation :=
  [plain base 33,
   ⟨⟨.fetch, site base 34, 4⟩, [⟨.write, offset space baseOffset, 16⟩], []⟩,
   plain base 35, plain base 36, plain base 37]

def publishedMemory (s : CPU) : Memory :=
  let p := offset (reg s 0) baseOffset
  (s.mem.write64 p (reg s 3 + reg s 4)).write64 (offset p 8) 0

def published (base : Word) (s : State) : State :=
  let a := s.cpu.writeReg64 (g 3) (reg s.cpu 3 + reg s.cpu 4)
  let b := a.setMem (publishedMemory s.cpu)
  let c := b.writeReg64 (g 5) (reg s.cpu 5 - reg s.cpu 4)
  let d := c.writeReg64 (g 6) (reg s.cpu 1 + reg s.cpu 4)
  {s with cpu := (d.writeReg64 (g 8) 0).setPC (site base 38)}

theorem publishMemoryView (s : CPU) :
    (publishedMemory s).read8 =
      encodeWord (encodeWord s.mem.read8 (offset (reg s 0) baseOffset) (reg s 3 + reg s 4))
        (offset (reg s 0) takenOffset) 0 := by
  simp only [publishedMemory, write64ByteView, offsetAdd]
  rfl

theorem publishPerm (s : CPU) : (publishedMemory s).perm = s.mem.perm := by
  simp only [publishedMemory, write64PermUnchanged]

theorem publishImage {base : Word} {s : CPU} (img : Image base s.mem)
    (apart : ∀ i j, i < 16 → j < 288 → offset (reg s 0) (baseOffset+i) ≠ offset base j) :
    Image base (publishedMemory s) := by
  unfold publishedMemory
  apply write64Image (write64Image img ?_ _) ?_
  · intro i j hi hj
    rw [offsetAdd]
    exact apart i j (by omega) hj
  · intro i j hi hj
    rw [offsetAdd, offsetAdd]
    simpa only [Nat.add_assoc] using apart (8+i) j (by omega) hj

theorem publishStep {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 33) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (writable : s.cpu.mem.canWrite (reg s.cpu 0) spaceSize = true)
    (apart : ∀ i j, i < 16 → j < 288 → offset (reg s.cpu 0) (baseOffset+i) ≠ offset base j) :
    Chain (step base stop) s (publishTrace base (reg s.cpu 0)) (published base s) := by
  let a := (s.cpu.writeReg64 (g 3) (reg s.cpu 3 + reg s.cpu 4)).setPC (site base 34)
  let b := (a.setMem (publishedMemory s.cpu)).setPC (site base 35)
  let c := (b.writeReg64 (g 5) (reg s.cpu 5 - reg s.cpu 4)).setPC (site base 36)
  let d := (c.writeReg64 (g 6) (reg s.cpu 1 + reg s.cpu 4)).setPC (site base 37)
  have updateBase : (program base).evalInst instructions[33] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 3) (g 3) (g 4) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      addNoCarry, a, State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      pc, site, offset, BitVec.add_assoc]
  have store : (program base).evalInst instructions[34] a = b := by
    change (program base).evalInst (.stp .W64 (g 3) .xzr (.Offset (g 0) 400)) a = b
    have wrBase : s.cpu.mem.canWrite (s.cpu.regs.regs 0#5 + 400#64) 8 = true :=
      writeSubset _ (reg s.cpu 0) spaceSize baseOffset 8 (by decide) writable
    have wrTaken : s.cpu.mem.canWrite (s.cpu.regs.regs 0#5 + 408#64) 8 = true :=
      writeSubset _ (reg s.cpu 0) spaceSize takenOffset 8 (by decide) writable
    simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, a, b, publishedMemory, Memory.writeSized, wrBase, wrTaken,
      State.setMem, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, site, offset, baseOffset, BitVec.add_assoc]
  have subWord (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x-y := by
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
    omega
  have setLen : (program base).evalInst instructions[35] b = c := by
    change (program base).evalInst (.addSubShift .W64 .SUB (g 5) (g 5) (g 4) .LSL 0) b = c
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      subWord, a, b, c, State.readReg, State.writeReg, State.advancePC, State.setPC, State.setMem,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
  have setSource : (program base).evalInst instructions[36] c = d := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 6) (g 1) (g 4) .LSL 0) c = d
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      addNoCarry, a, b, c, d, State.readReg, State.writeReg, State.advancePC, State.setPC, State.setMem,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
  have setIndex : (program base).evalInst instructions[37] d = (published base s).cpu := by
    change (program base).evalInst (.moveWide .W64 .MOVZ (g 8) 0 0) d = _
    simp [Program.evalInst, execInstWithSvc, execMoveWide, a, b, c, d, published,
      State.writeReg, State.writeReg64, State.setMem, State.advancePC, State.setPC,
      site, offset, BitVec.add_assoc]
  have newImage := publishImage img apart
  have h33 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨33, by decide⟩)
    img live pc (away _) updateBase rfl (o := plain base 33) (by simp [plain, observe, instructions, pc])
  have h34 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨34, by decide⟩)
    img live rfl (away _) store rfl
    (o := ⟨⟨.fetch, site base 34, 4⟩, [⟨.write, offset (reg s.cpu 0) baseOffset, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, offset, baseOffset])
  have h35 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨35, by decide⟩)
    newImage live rfl (away _) setLen rfl (o := plain base 35) rfl
  have h36 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨36, by decide⟩)
    newImage live rfl (away _) setSource rfl (o := plain base 36) rfl
  have h37 := atStep (s := {s with cpu := d}) (t := published base s) (i := ⟨37, by decide⟩)
    newImage live rfl (away _) setIndex rfl (o := plain base 37) rfl
  exact chainAppend h33 (chainAppend h34 (chainAppend h35 (chainAppend h36 h37)))

end Quic.CrxCompact.ARM64

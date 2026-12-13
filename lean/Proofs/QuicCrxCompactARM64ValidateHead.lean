import Proofs.QuicCrxCompactARM64ValidateTail

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def headerTrace (base space : Word) : List Observation :=
  [⟨⟨.fetch, site base 0, 4⟩, [⟨.read, offset space countOffset, 8⟩], []⟩,
    plain base 1, plain base 2,
    ⟨⟨.fetch, site base 3, 4⟩, [⟨.read, offset space baseOffset, 16⟩], []⟩,
    plain base 4, plain base 5]

def loadedHeader (base : Word) (s : State) : State :=
  let p := reg s.cpu 0#5
  let count := s.cpu.mem.read64 (offset p countOffset)
  let origin := s.cpu.mem.read64 (offset p baseOffset)
  let taken := s.cpu.mem.read64 (offset p takenOffset)
  let flags := (AddWithCarry64 count (~~~4#64) true).2
  let a := (s.cpu.writeReg64 (g 2) count).setPState flags
  let b := (a.writeReg64 (g 3) origin).writeReg64 (g 4) taken
  {s with cpu := (b.writeReg64 (g 5) 0).setPC (site base (if count = 0#64 then 24 else 6))}

theorem readHeader {base stop : Word} {s : State} (pc : s.cpu.pc = site base 0)
    (live : s.cpu.status = .Running) (img : Image base s.cpu.mem)
    (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (read : s.cpu.mem.canRead (reg s.cpu 0#5) spaceSize = true)
    (countBound : (s.cpu.mem.read64 (offset (reg s.cpu 0#5) countOffset)).toNat ≤ 4) :
    Chain (step base stop) s (headerTrace base (reg s.cpu 0#5)) (loadedHeader base s) := by
  let p := reg s.cpu 0#5
  let count := s.cpu.mem.read64 (offset p countOffset)
  let origin := s.cpu.mem.read64 (offset p baseOffset)
  let taken := s.cpu.mem.read64 (offset p takenOffset)
  let flags := (AddWithCarry64 count (~~~4#64) true).2
  let a := (s.cpu.writeReg64 (g 2) count).setPC (site base 1)
  let b := (a.setPState flags).setPC (site base 2)
  let c := b.setPC (site base 3)
  let d := ((c.writeReg64 (g 3) origin).writeReg64 (g 4) taken).setPC (site base 4)
  let e := (d.writeReg64 (g 5) 0).setPC (site base 5)
  have loadCount : (program base).evalInst instructions[0] s.cpu = a := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 2) (.Offset (g 0) 416)) s.cpu = a
    have rd : s.cpu.mem.canRead (s.cpu.regs.read 0#5 + 416#64) 8 = true :=
      readSubset _ p spaceSize countOffset 8 (by decide) read
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, rd, a, p, count, countOffset,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, site, offset]
  have compare : (program base).evalInst instructions[1] a = b := by
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (g 2) 4 false) a = b
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, a, b, flags,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
  have next : (program base).evalInst instructions[2] b = c := by
    change (program base).evalInst (.bCond .HI 264) b = c
    have flag : ConditionHolds .HI flags = false := (subHi count 4#64).trans
      (decide_eq_false (by exact Nat.not_lt.mpr countBound))
    simp [Program.evalInst, execInstWithSvc, a, b, c, flag, State.setPC, State.setPState,
      State.advancePC, site, offset, BitVec.add_assoc]
  have loadBase : (program base).evalInst instructions[3] c = d := by
    change (program base).evalInst (.ldp .W64 false (g 3) (g 4) (.Offset (g 0) 400)) c = d
    have rd400 : s.cpu.mem.canRead (s.cpu.regs.regs 0#5 + 400#64) 8 = true :=
      readSubset _ p spaceSize baseOffset 8 (by decide) read
    have rd408 : s.cpu.mem.canRead (s.cpu.regs.regs 0#5 + 408#64) 8 = true :=
      readSubset _ p spaceSize takenOffset 8 (by decide) read
    simp [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, Memory.readSized, a, b, c, d, p, origin, taken,
      rd400, rd408, State.readReg64, State.writeReg, State.writeReg64, State.setPC,
      State.setPState, State.advancePC, RegFile.read, RegFile.write, baseOffset, takenOffset,
      site, offset, BitVec.add_assoc]
  have zero : (program base).evalInst instructions[4] d = e := by
    change (program base).evalInst (.moveWide .W64 .MOVZ (g 5) 0 0) d = _
    simp [Program.evalInst, execInstWithSvc, execMoveWide, d, e,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, site, offset, BitVec.add_assoc]
  have branch : (program base).evalInst instructions[5] e = (loadedHeader base s).cpu := by
    change (program base).evalInst (.cbz .W64 false (g 2) 76) e = _
    have hv : e.readReg .W64 (g 2#5) = count := by
      simp [e, d, c, b, a, State.readReg, State.readReg64, State.writeReg64, State.setPC,
        State.setPState, RegFile.read, RegFile.write]
    change (if e.readReg .W64 (g 2#5) == 0#64 then e.setPC (e.pc + 76#64) else e.advancePC) = _
    rw [hv]
    by_cases empty : s.cpu.mem.read64 (reg s.cpu 0#5 + BitVec.ofNat 64 countOffset) = 0#64 <;>
      simp [e, d, c, b, a, loadedHeader, empty, count, p, origin, taken, flags,
        State.writeReg64, State.setPState, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
  have h0 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨0, by decide⟩)
    img live pc (away _) loadCount rfl
    (o := ⟨⟨.fetch, site base 0, 4⟩, [⟨.read, offset p countOffset, 8⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, pc, p, countOffset, offset])
  have h1 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨1, by decide⟩)
    img live rfl (away _) compare rfl (o := plain base 1) rfl
  have h2 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨2, by decide⟩)
    img live rfl (away _) next rfl (o := plain base 2) rfl
  have h3 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨3, by decide⟩)
    img live rfl (away _) loadBase rfl
    (o := ⟨⟨.fetch, site base 3, 4⟩, [⟨.read, offset p baseOffset, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, c, b, a, p, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, baseOffset, offset])
  have h4 := atStep (s := {s with cpu := d}) (t := {s with cpu := e}) (i := ⟨4, by decide⟩)
    img live rfl (away _) zero rfl (o := plain base 4) rfl
  have h5 := atStep (s := {s with cpu := e}) (t := loadedHeader base s) (i := ⟨5, by decide⟩)
    img live rfl (away _) branch rfl (o := plain base 5) rfl
  exact chainAppend h0 (chainAppend h1 (chainAppend h2 (chainAppend h3 (chainAppend h4 h5))))

end Quic.CrxCompact.ARM64

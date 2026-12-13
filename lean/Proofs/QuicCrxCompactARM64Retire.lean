import Proofs.QuicCrxCompactARM64Ranges

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def slideTrace (base p : Word) : List Observation :=
  [plain base 61,
    ⟨⟨.fetch, site base 62, 4⟩, [⟨.read, offset p 16, 16⟩], []⟩,
    ⟨⟨.fetch, site base 63, 4⟩, [⟨.write, p, 16⟩], []⟩,
    plain base 64, plain base 65]

def slidOne (base : Word) (s : State) : State :=
  let p := reg s.cpu 6
  let x := s.cpu.mem.read64 (offset p 16)
  let y := s.cpu.mem.read64 (offset p 24)
  let a := (s.cpu.writeReg64 (g 7) x).writeReg64 (g 9) y
  let b := (a.setMem (storeRange s.cpu.mem p x y)).writeReg64 (g 6) (offset p 16)
  {s with cpu := (b.writeReg64 (g 2) (reg s.cpu 2 - 1)).setPC (site base 61)}

theorem slideOne {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 61) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (more : reg s.cpu 2 ≠ 0)
    (read16 : s.cpu.mem.canRead (offset (reg s.cpu 6) 16) 8 = true)
    (read24 : s.cpu.mem.canRead (offset (reg s.cpu 6) 24) 8 = true)
    (writeFirst : s.cpu.mem.canWrite (reg s.cpu 6) 8 = true)
    (writeLast : s.cpu.mem.canWrite (offset (reg s.cpu 6) 8) 8 = true)
    (apart : ∀ i j, i < 16 → j < 288 → offset (reg s.cpu 6) i ≠ offset base j) :
    Chain (step base stop) s (slideTrace base (reg s.cpu 6)) (slidOne base s) := by
  let p := reg s.cpu 6
  let x := s.cpu.mem.read64 (offset p 16)
  let y := s.cpu.mem.read64 (offset p 24)
  let a := s.cpu.setPC (site base 62)
  let b := ((a.writeReg64 (g 7) x).writeReg64 (g 9) y).setPC (site base 63)
  let m := storeRange s.cpu.mem p x y
  let c := ((b.setMem m).writeReg64 (g 6) (offset p 16)).setPC (site base 64)
  let d := (c.writeReg64 (g 2) (reg s.cpu 2 - 1)).setPC (site base 65)
  have branch : (program base).evalInst instructions[61] s.cpu = a := by
    change (program base).evalInst (.cbz .W64 false (g 2) 36) s.cpu = a
    have test : reg s.cpu 2#5 ≠ 0#64 := more
    simp [Program.evalInst, execInstWithSvc, a, State.readReg, test,
      State.setPC, State.advancePC, pc, site, offset, BitVec.add_assoc]
  have load : (program base).evalInst instructions[62] a = b := by
    change (program base).evalInst (.ldp .W64 false (g 7) (g 9) (.Offset (g 6) 16)) a = b
    have rd16 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 16#64) 8 = true := read16
    have rd24 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 24#64) 8 = true := read24
    simp [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, Memory.readSized, a, b, x, y, p, rd16, rd24,
      State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      site, offset, BitVec.add_assoc]
  have store : (program base).evalInst instructions[63] b = c := by
    change (program base).evalInst (.stp .W64 (g 7) (g 9) (.PostIndex (g 6) 16)) b = c
    have wr0 : s.cpu.mem.canWrite (s.cpu.regs.regs 6#5) 8 = true := writeFirst
    have wr8 : s.cpu.mem.canWrite (s.cpu.regs.regs 6#5 + 8#64) 8 = true := writeLast
    simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, a, b, c, m, x, y, p, storeRange, Memory.writeSized,
      wr0, wr8, State.setMem, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
  have sub : (program base).evalInst instructions[64] c = d := by
    change (program base).evalInst (.addSubImm .W64 .SUB (g 2) (g 2) 1 false) c = d
    have subOne (v : Word) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v - 1#64 :=
      subWord v 1#64
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, subOne,
      a, b, c, d, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.setMem, State.setPC, State.advancePC, site, offset,
      BitVec.add_assoc]
  have back : (program base).evalInst instructions[65] d = (slidOne base s).cpu := by
    change (program base).evalInst (.b (-16)) d = _
    simp [Program.evalInst, execInstWithSvc, a, b, c, d, m, x, y, p, slidOne,
      State.setPC, State.writeReg64, State.setMem, site, offset, BitVec.add_assoc]
  have imgAfter := storeRangeImage img apart x y
  have h61 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨61, by decide⟩)
    img live pc (away _) branch rfl (o := plain base 61) (by simp [plain, observe, instructions, pc])
  have h62 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨62, by decide⟩)
    img live rfl (away _) load rfl
    (o := ⟨⟨.fetch, site base 62, 4⟩, [⟨.read, offset p 16, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, p, State.setPC, State.readReg64, offset])
  have h63 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨63, by decide⟩)
    img live rfl (away _) store rfl
    (o := ⟨⟨.fetch, site base 63, 4⟩, [⟨.write, p, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, b, p, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write])
  have h64 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨64, by decide⟩)
    imgAfter live rfl (away _) sub rfl (o := plain base 64) rfl
  have h65 := atStep (s := {s with cpu := d}) (t := slidOne base s) (i := ⟨65, by decide⟩)
    imgAfter live rfl (away _) back rfl (o := plain base 65) rfl
  exact chainAppend h61 (chainAppend h62 (chainAppend h63 (chainAppend h64 h65)))

def firstEndWord (s : State) : Word := s.cpu.mem.read64 (offset (reg s.cpu 0) 432)

def retiredCount (base : Word) (s : State) : State :=
  let y := firstEndWord s
  let a := s.cpu.writeReg64 (g 9) y
  if y ≠ 0 then {s with cpu := a.setPC (site base 70)}
  else
    let n := reg s.cpu 2 - 1
    let m := s.cpu.mem.write64 (offset (reg s.cpu 0) countOffset) n
    let b := (a.writeReg64 (g 2) n).setMem m
    {s with cpu := (b.writeReg64 (g 6) (firstRangeAddress s)).setPC (site base 61)}

def retireTrace (base space : Word) (remove : Bool) : List Observation :=
  [⟨⟨.fetch, site base 56, 4⟩, [⟨.read, offset space 432, 8⟩], []⟩, plain base 57] ++
    if remove then [plain base 58,
      ⟨⟨.fetch, site base 59, 4⟩, [⟨.write, offset space countOffset, 8⟩], []⟩,
      plain base 60] else []

theorem retireEntry {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 56) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (read : s.cpu.mem.canRead (offset (reg s.cpu 0) 432) 8 = true)
    (wr : s.cpu.mem.canWrite (offset (reg s.cpu 0) countOffset) 8 = true)
    (apart : ∀ i j, i < 8 → j < 288 →
      offset (offset (reg s.cpu 0) countOffset) i ≠ offset base j) :
    Chain (step base stop) s
      (retireTrace base (reg s.cpu 0) (decide (firstEndWord s = 0))) (retiredCount base s) := by
  let y := firstEndWord s
  let a := (s.cpu.writeReg64 (g 9) y).setPC (site base 57)
  have load : (program base).evalInst instructions[56] s.cpu = a := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 9) (.Offset (g 0) 432)) s.cpu = a
    have rd : s.cpu.mem.canRead (s.cpu.regs.read 0#5 + 432#64) 8 = true := read
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, Memory.readSized, a, y, firstEndWord,
      State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      pc, site, offset, BitVec.add_assoc, rd]
  have h56 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨56, by decide⟩)
    img live pc (away _) load rfl
    (o := ⟨⟨.fetch, site base 56, 4⟩, [⟨.read, offset (reg s.cpu 0) 432, 8⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, offset, pc])
  by_cases empty : firstEndWord s = 0#64
  · let b := a.setPC (site base 58)
    let n := reg s.cpu 2 - 1
    let c := (b.writeReg64 (g 2) n).setPC (site base 59)
    let m := s.cpu.mem.write64 (offset (reg s.cpu 0) countOffset) n
    let d := (c.setMem m).setPC (site base 60)
    have branch : (program base).evalInst instructions[57] a = b := by
      change (program base).evalInst (.cbz .W64 true (g 9) 52) a = b
      simp [Program.evalInst, execInstWithSvc, a, b, y, empty,
        State.readReg, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
        RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
    have sub : (program base).evalInst instructions[58] b = c := by
      change (program base).evalInst (.addSubImm .W64 .SUB (g 2) (g 2) 1 false) b = c
      have subOne (v : Word) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v - 1#64 :=
        subWord v 1#64
      simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, subOne,
        a, b, c, n, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        RegFile.read, RegFile.write, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
    have store : (program base).evalInst instructions[59] c = d := by
      change (program base).evalInst (.str .X64 (g 2) (.Offset (g 0) 416)) c = d
      have write : s.cpu.mem.canWrite (s.cpu.regs.regs 0#5 + 416#64) 8 = true := wr
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, a, b, c, d, m, n, Memory.writeSized, write, countOffset,
        State.setMem, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
        RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
    have address : (program base).evalInst instructions[60] d = (retiredCount base s).cpu := by
      change (program base).evalInst (.addSubImm .W64 .ADD (g 6) (g 0) 424 false) d = _
      simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addNoCarry,
        a, b, c, d, m, n, y, retiredCount, empty, firstRangeAddress, rangesOffset,
        State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        RegFile.read, RegFile.write, State.setMem, State.setPC, State.advancePC,
        site, offset, BitVec.add_assoc]
    have h57 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨57, by decide⟩)
      img live rfl (away _) branch rfl (o := plain base 57) rfl
    have h58 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨58, by decide⟩)
      img live rfl (away _) sub rfl (o := plain base 58) rfl
    have h59 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨59, by decide⟩)
      img live rfl (away _) store rfl
      (o := ⟨⟨.fetch, site base 59, 4⟩, [⟨.write, offset (reg s.cpu 0) countOffset, 8⟩], []⟩)
      (by simp [observe, instructions, evalAddrMode, a, b, c, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, offset, countOffset])
    have h60 := atStep (s := {s with cpu := d}) (t := retiredCount base s) (i := ⟨60, by decide⟩)
      (write64Image img apart n) live rfl (away _) address (by simp [retiredCount, empty]) (o := plain base 60) rfl
    simpa [retireTrace, empty] using chainAppend h56 (chainAppend h57 (chainAppend h58 (chainAppend h59 h60)))
  · have branch : (program base).evalInst instructions[57] a = (retiredCount base s).cpu := by
      change (program base).evalInst (.cbz .W64 true (g 9) 52) a = _
      simp [Program.evalInst, execInstWithSvc, a, retiredCount, y, empty,
        State.readReg, State.readReg64, State.writeReg64, State.setPC,
        RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
    have h57 := atStep (s := {s with cpu := a}) (t := retiredCount base s) (i := ⟨57, by decide⟩)
      img live rfl (away _) branch (by simp [retiredCount, empty]) (o := plain base 57) rfl
    simpa [retireTrace, empty] using chainAppend h56 h57

theorem slideExit {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 61) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (done : reg s.cpu 2 = 0) :
    Chain (step base stop) s [plain base 61] {s with cpu := s.cpu.setPC (site base 70)} := by
  have jump : (program base).evalInst instructions[61] s.cpu = s.cpu.setPC (site base 70) := by
    change (program base).evalInst (.cbz .W64 false (g 2) 36) s.cpu = _
    have test : reg s.cpu 2#5 = 0#64 := done
    simp [Program.evalInst, execInstWithSvc, State.readReg, test,
      State.setPC, pc, site, offset, BitVec.add_assoc]
  exact atStep img live pc (away ⟨61, by decide⟩) jump rfl (by simp [plain, observe, instructions, pc])

end Quic.CrxCompact.ARM64

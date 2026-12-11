import Proofs.QuicDetectLossARM64Init
import Proofs.QuicDetectLossARM64SavedFrame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress
private def atPC (base : Word) (i : Nat) (s : State) := s.setPC (addr base i)

/-- Initialise the new-loss accumulator and the history span before the
linked sent-count gate. Only the three private span words are written. -/
theorem start_ring_scan (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 41) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (writeEarliest : s.mem.canWrite (s.sp + 144) 8 = true)
    (writeLatest : s.mem.canWrite (s.sp + 152) 8 = true)
    (writeSpan : s.mem.canWrite (s.sp + 160) 8 = true)
    (countReadable : s.mem.canRead (value s 19#5 + 2216) 8 = true)
    (countSeparate : Separated (value s 19#5 + 2216) 8 s.sp 176) :
    let count := s.mem.read64 (value s 19#5 + 2216)
    let m := ((s.mem.write64 (s.sp + 144) 0).write64 (s.sp + 152) 0).write64 (s.sp + 160) 0
    ∃ t, Fetched (program base) s
      [.fetch (addr base 41) 4, .fetch (addr base 42) 4, .fetch (addr base 43) 4,
        .write (s.sp + 144) 16, .fetch (addr base 44) 4, .write (s.sp + 160) 8,
        .fetch (addr base 45) 4, .read (value s 19#5 + 2216) 8,
        .fetch (addr base 46) 4] t ∧
      t.pc = addr base (if count = 0#64 then 130 else 47) ∧
      t.sp = s.sp ∧ t.mem = m ∧ HasImage base t.mem ∧ t.status = .Running ∧
      value t 9#5 = count ∧ value t 24#5 = 0 ∧ value t 26#5 = 0 ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → reg ≠ 24#5 → reg ≠ 26#5 → value t reg = value s reg := by
  let countAddress := value s 19#5 + 2216
  let count := s.mem.read64 countAddress
  let low := s.mem.write64 (s.sp + 144) 0
  let pair := low.write64 (s.sp + 152) 0
  let memory := pair.write64 (s.sp + 160) 0
  let zeroMax := Instr.moveWide .W64 .MOVZ (.gpr 26) 0 0
  let zeroIndex := Instr.moveWide .W64 .MOVZ (.gpr 24) 0 0
  let zeroPair := Instr.stp .W64 .xzr .xzr (.Offset .sp 144)
  let zeroSpan := Instr.str .X64 .xzr (.Offset .sp 160)
  let readCount := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2216)
  let gate := Instr.cbz .W64 false (.gpr 9) 336
  let a := atPC base 42 (set s 26 0)
  let b := atPC base 43 (set a 24 0)
  let c := atPC base 44 (b.setMem pair)
  let d := atPC base 45 (c.setMem memory)
  let e := atPC base 46 (set d 9 count)
  let t := atPC base (if count = 0#64 then 130 else 47) e
  have imageLow : HasImage base low := stableImage base _ _ _ image
    (stackWordSeparated base s.sp 144 frame (by decide))
  have imagePair : HasImage base pair := stableImage base _ _ _ imageLow
    (stackWordSeparated base s.sp 152 frame (by decide))
  have imageMemory : HasImage base memory := stableImage base _ _ _ imagePair
    (stackWordSeparated base s.sp 160 frame (by decide))
  have outside (offset : Nat) (fit : offset + 8 ≤ 176) :
      Separated countAddress 8 (s.sp + BitVec.ofNat 64 offset) 8 := by
    intro i hi j hj
    rw [BitVec.add_assoc s.sp, ← BitVec.ofNat_add]
    exact countSeparate i hi _ (by omega)
  have countLow := (wordStable s.mem (s.sp + 144) countAddress 0 (outside 144 (by decide))).2.2
  have countPair := (wordStable low (s.sp + 152) countAddress 0 (outside 152 (by decide))).2.2
  have countSpan := (wordStable pair (s.sp + 160) countAddress 0 (outside 160 (by decide))).2.2
  have keepCount : memory.read64 countAddress = count :=
    countSpan.trans (countPair.trans countLow)
  have writeHigh : pair.canWrite (s.sp + 160) 8 = true := by
    change (low.write64 (s.sp + 152) 0).canWrite (s.sp + 160) 8 = true
    rw [write64_canWrite]
    change (s.mem.write64 (s.sp + 144) 0).canWrite (s.sp + 160) 8 = true
    rw [write64_canWrite]
    exact writeSpan
  have e0 : (program base).evalInst zeroMax s = a := by
    simp [zeroMax, Program.evalInst, execInstWithSvc, a, atPC, addr, set, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst zeroIndex a = b := by
    simp [zeroIndex, Program.evalInst, execInstWithSvc, a, b, atPC, addr, set, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst zeroPair b = c := by
    change (if !b.spAligned then _ else _) = _
    rw [show b.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + 144) 8 && s.mem.canWrite (s.sp + 144 + 8) 8) then _ else _) = _
    have right : s.sp + 144 + 8 = s.sp + 152 := by bv_omega
    rw [right, writeEarliest, writeLatest]
    simp [c, b, a, pair, low, atPC, addr, set, State.setMem, State.setPC, State.advancePC,
      State.writeReg64, State.readReg64, Memory.writeSized, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst zeroSpan c = d := by
    change (if !c.spAligned then _ else _) = _
    rw [show c.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(pair.canWrite (s.sp + 160) 8) then _ else _) = _
    rw [writeHigh]
    simp [d, c, b, a, memory, atPC, addr, set, State.setMem, State.setPC, State.advancePC,
      State.writeReg64, State.readReg64, Memory.writeSized, instructionAddress, BitVec.add_assoc]
  have conn : value d 19#5 = value s 19#5 := by
    simp [d, c, b, a, atPC, set, value, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read]
  have readGrant : d.mem.canRead (value d 19#5 + 2216) 8 = true := by
    rw [conn]
    change memory.canRead countAddress 8 = true
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _
      (write64_canRead _ _ _ _ _ countReadable))
  have e4 : (program base).evalInst readCount d = e := by
    rw [show (program base).evalInst readCount d = _ from loadAt base d 9 19#5 2216 readGrant, conn]
    change (set d 9 (memory.read64 countAddress)).advancePC = e
    rw [keepCount]
    simp [e, d, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have loaded : value e 9#5 = count := by
    simp [e, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e5 : (program base).evalInst gate e = t := by
    simp [gate, Program.evalInst, execInstWithSvc]
    rw [show e.readReg .W64 (.gpr 9#5) = count from loaded]
    by_cases empty : count = 0#64
    · rw [if_pos empty]
      simp [t, e, atPC, addr, empty, State.setPC, instructionAddress, BitVec.add_assoc]
    · rw [if_neg empty]
      simp [t, e, atPC, addr, empty, State.setPC, State.advancePC, instructionAddress, BitVec.add_assoc]
  have last := stepAt base e t t ⟨46, by decide⟩ gate imageMemory running rfl
    (by decide +kernel) e5 (.done t)
  have next4 := stepAt base d e t ⟨45, by decide⟩ readCount imageMemory running rfl
    (by decide +kernel) e4 last
  have next3 := stepAt base c d t ⟨44, by decide⟩ zeroSpan imagePair running rfl
    (by decide +kernel) e3 next4
  have next2 := stepAt base b c t ⟨43, by decide⟩ zeroPair image running rfl
    (by decide +kernel) e2 next3
  have next1 := stepAt base a b t ⟨42, by decide⟩ zeroIndex image running rfl
    (by decide +kernel) e1 next2
  have run := stepAt base s a t ⟨41, by decide⟩ zeroMax image running pc (by decide +kernel) e0 next1
  refine ⟨t, ?_, rfl, rfl, rfl, imageMemory, running, loaded, ?_, ?_, ?_⟩
  · simpa only [observe, zeroMax, zeroIndex, zeroPair, zeroSpan, readCount, gate, pc,
      show a.pc = addr base 42 from rfl, show b.pc = addr base 43 from rfl,
      show c.pc = addr base 44 from rfl, show d.pc = addr base 45 from rfl, show e.pc = addr base 46 from rfl,
      show b.readReg64 .sp = s.sp from rfl, show c.readReg64 .sp = s.sp from rfl,
      show d.readReg64 (.gpr 19) = value s 19#5 from conn] using run
  all_goals
    try (intro reg h9 h24 h26)
    simp [t, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, *]

/-- The occupied-ring entry initializes its cursor from the buddy trailer.
Only the private cursor pair is written. -/
theorem load_history_trailer (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 47) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (capRead : s.mem.canRead (value s 19#5 + 2200) 8 = true)
    (offsetRead : s.mem.canRead (value s 19#5 + 2192) 8 = true)
    (trailer : Word)
    (trailerEq : trailer = value s 27#5 +
      (s.mem.read64 (value s 19#5 + 2192) + (s.mem.read64 (value s 19#5 + 2200) <<< (7 : Nat))))
    (countRead : s.mem.canRead (trailer + 16) 8 = true)
    (historyRead : s.mem.canRead trailer 8 = true)
    (cursorWrite : s.mem.canWrite (s.sp + 128) 8 = true)
    (countWrite : s.mem.canWrite (s.sp + 136) 8 = true) :
    let first := value s 27#5 + s.mem.read64 trailer
    let count := s.mem.read64 (trailer + 16)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 47) 4, .read (value s 19#5 + 2200) 8,
        .fetch (addr base 48) 4, .read (value s 19#5 + 2192) 8,
        .fetch (addr base 49) 4, .fetch (addr base 50) 4,
        .fetch (addr base 51) 4, .read (trailer + 16) 8,
        .fetch (addr base 52) 4, .read trailer 8,
        .fetch (addr base 53) 4, .fetch (addr base 54) 4, .write (s.sp + 128) 16] t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧
      t.mem = (s.mem.write64 (s.sp + 128) first).write64 (s.sp + 136) count ∧
      HasImage base t.mem ∧ t.status = .Running ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → reg ≠ 10#5 → value t reg = value s reg := by
  let cap := s.mem.read64 (value s 19#5 + 2200)
  let offset := s.mem.read64 (value s 19#5 + 2192)
  let payload := offset + (cap <<< (7 : Nat))
  let length := s.mem.read64 (trailer + 16)
  let history := s.mem.read64 trailer
  let first := value s 27#5 + history
  let low := s.mem.write64 (s.sp + 128) first
  let memory := low.write64 (s.sp + 136) length
  let loadCap := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2200)
  let loadOffset := Instr.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2192)
  let shiftCap := Instr.addSubShift .W64 .ADD (.gpr 9) (.gpr 10) (.gpr 9) .LSL 7
  let locate := Instr.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 9) .LSL 0
  let loadLength := Instr.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 16)
  let loadHistory := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0)
  let commit := Instr.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 128)
  let a := atPC base 48 (set s 9 cap)
  let b := atPC base 49 (set a 10 offset)
  let c := atPC base 50 (set b 9 payload)
  let d := atPC base 51 (set c 9 trailer)
  let e := atPC base 52 (set d 10 length)
  let f := atPC base 53 (set e 9 history)
  let g := atPC base 54 (set f 9 first)
  let t := atPC base 55 (g.setMem memory)
  have e0 : (program base).evalInst loadCap s = a := by
    rw [show (program base).evalInst loadCap s = _ from loadAt base s 9 19#5 2200 capRead]
    simp [a, atPC, addr, cap, set, State.setPC, State.advancePC, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have aConn : value a 19#5 = value s 19#5 := by
    simp [a, atPC, set, value, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have e1 : (program base).evalInst loadOffset a = b := by
    have hasRead : a.mem.canRead (value a 19#5 + 2192) 8 = true := by rw [aConn]; exact offsetRead
    rw [show (program base).evalInst loadOffset a = _ from loadAt base a 10 19#5 2192 hasRead, aConn]
    simp [b, a, atPC, addr, offset, set, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst shiftCap b = c := by
    simp [shiftCap, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd,
      c, b, a, atPC, addr, payload, set, State.setPC, State.advancePC, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst locate c = d := by
    simp [locate, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd,
      d, c, b, a, atPC, addr, trailerEq, cap, offset, payload, value, set, State.setPC,
      State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have dTrailer : value d 9#5 = trailer := by
    simp [d, atPC, set, value, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have eTrailer : value e 9#5 = trailer := by
    simpa [e, atPC, set, value, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      using dTrailer
  have e4 : (program base).evalInst loadLength d = e := by
    have hasRead : d.mem.canRead (value d 9#5 + 16) 8 = true := by rw [dTrailer]; exact countRead
    rw [show (program base).evalInst loadLength d = _ from loadAt base d 10 9#5 16 hasRead, dTrailer, show d.mem = s.mem from rfl]
    simp [e, d, atPC, addr, length, set, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have e5 : (program base).evalInst loadHistory e = f := by
    have hasRead : e.mem.canRead (value e 9#5 + 0) 8 = true := by
      rw [eTrailer, show trailer + 0 = trailer by exact BitVec.add_zero trailer]
      exact historyRead
    rw [show (program base).evalInst loadHistory e = _ from loadAt base e 9 9#5 0 hasRead, eTrailer, show trailer + 0 = trailer by exact BitVec.add_zero trailer,
      show e.mem = s.mem from rfl]
    simp [f, e, atPC, addr, history, set, State.setPC, State.advancePC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have e6 : (program base).evalInst locate f = g := by
    simp [locate, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd,
      g, f, e, d, c, b, a, atPC, addr, first, value, set, State.setPC, State.advancePC,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, instructionAddress, BitVec.add_assoc]
  have e7 : (program base).evalInst commit g = t := by
    change (if !g.spAligned then _ else _) = _
    rw [show g.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + 128) 8 && s.mem.canWrite (s.sp + 128 + 8) 8) then _ else _) = _
    rw [show s.sp + 128 + 8 = s.sp + 136 by bv_omega, cursorWrite, countWrite]
    simp [t, g, f, e, d, c, b, a, memory, low, atPC, addr, set, State.setMem, State.setPC,
      State.advancePC, State.writeReg64, State.readReg64, Memory.writeSized, RegFile.write,
      RegFile.read, instructionAddress, BitVec.add_assoc]
  have last := stepAt base g t t ⟨54, by decide⟩ commit image running rfl (by decide +kernel) e7 (.done t)
  have run6 := stepAt base f g t ⟨53, by decide⟩ locate image running rfl (by decide +kernel) e6 last
  have run5 := stepAt base e f t ⟨52, by decide⟩ loadHistory image running rfl (by decide +kernel) e5 run6
  have run4 := stepAt base d e t ⟨51, by decide⟩ loadLength image running rfl (by decide +kernel) e4 run5
  have run3 := stepAt base c d t ⟨50, by decide⟩ locate image running rfl (by decide +kernel) e3 run4
  have run2 := stepAt base b c t ⟨49, by decide⟩ shiftCap image running rfl (by decide +kernel) e2 run3
  have run1 := stepAt base a b t ⟨48, by decide⟩ loadOffset image running rfl (by decide +kernel) e1 run2
  have run := stepAt base s a t ⟨47, by decide⟩ loadCap image running pc (by decide +kernel) e0 run1
  have imageLow : HasImage base low :=
    stableImage base (s.sp + 128) s.mem first image (stackWordSeparated base s.sp 128 frame (by decide))
  have imageOut : HasImage base memory :=
    stableImage base (s.sp + 136) low length imageLow (stackWordSeparated base s.sp 136 frame (by decide))
  refine ⟨t, ?_, rfl, rfl, rfl, imageOut, running, ?_⟩
  · simpa only [observe, loadCap, loadOffset, shiftCap, locate, loadLength, loadHistory, commit,
      pc, show a.pc = addr base 48 from rfl, show b.pc = addr base 49 from rfl,
      show c.pc = addr base 50 from rfl, show d.pc = addr base 51 from rfl,
      show e.pc = addr base 52 from rfl, show f.pc = addr base 53 from rfl,
      show g.pc = addr base 54 from rfl, value, show a.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) from aConn,
      show d.readReg64 (.gpr 9) = trailer from dTrailer, show e.readReg64 (.gpr 9) = trailer from eTrailer,
      show trailer + 0 = trailer by exact BitVec.add_zero trailer, List.cons_append, List.nil_append,
      show g.readReg64 .sp = s.sp from rfl] using run
  · intro reg h9 h10
    simp [t, g, f, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, h9, h10]

end Quic.DetectLoss.ARM64

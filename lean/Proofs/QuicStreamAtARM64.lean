import Expected.QuicStreamAtARM64
import Proofs.QuicStreamAtContract
import Proofs.QuicRd8ARM64

namespace Quic.StreamAt.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (Fetched observe stableCell stableAll)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
set_option maxHeartbeats 7000000

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0),
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0),
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 3) (.gpr 3) .LSL 2,
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 3) (.gpr 5) .LSL 1,
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 4) (.gpr 3) .LSL 5,
   .str .X64 (.gpr 3) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem image_matches : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image .linuxArm := by
  decide +kernel

inductive Recorded (base : Address) : State → List Registered.TraceEvent → State → Prop where
  | done (s : State) : Recorded base s [] s
  | next {s t : State} {events : List Registered.TraceEvent}
      (i : Fin words.length)
      (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some (instructions[i.val]'i.isLt))
      (tail : Recorded base ((program base).evalInst (instructions[i.val]'i.isLt) s) events t) :
      Recorded base s (observe s (instructions[i.val]'i.isLt) :: events) t

theorem Recorded.forget {base : Address} {s t : State} {events : List Registered.TraceEvent}
    (run : Recorded base s events t) : Fetched (program base) s events t := by
  induction run with
  | done => exact .done _
  | next _ _ live fetch _ ih => exact .next live fetch ih

private theorem fetchedAt {base : Address} {s t u : State} {events : List Registered.TraceEvent}
    {event : Registered.TraceEvent} (i : Fin words.length) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observe s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Recorded base t events u) :
    Recorded base s (event :: events) u := by
  rw [← seen]
  apply Recorded.next i pc running
  · rw [pc]
    obtain ⟨aligned, executable, word⟩ := loaded i
    have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
      have atSite := congrArg (fun l : List (Option Instr) => l[i.val]?) image_decodes
      dsimp only at atSite
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
      exact Option.some.inj atSite
    simp only [program, Program.fetchMem, aligned, executable, word, decodes, Bool.not_true]
    rfl
  · rw [next]
    exact tail

private theorem stableImage {base p : Address} {m : Memory} (value : Address) (loaded : HasImage base m)
    (apart : ∀ i j, i < 32 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 8 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem wordByte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem unique {base : Address} {s a b : State} {left right : List Registered.TraceEvent}
    (ha : Fetched (program base) s left a) (hb : Fetched (program base) s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem noCarryAdd (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

theorem replayAt (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, Recorded load.actualEntry s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let index := (input s).index
  let table := (input s).table
  let value := (input s).word
  let five := index + (index <<< (2 : Nat))
  let eleven := index + (five <<< (1 : Nat))
  let s1 := (s.writeReg64 (.gpr 3) index).advancePC
  let s2 := (s1.writeReg64 (.gpr 4) table).advancePC
  let s3 := (s2.writeReg64 (.gpr 5) five).advancePC
  let s4 := (s3.writeReg64 (.gpr 3) eleven).advancePC
  let s5 := (s4.writeReg64 (.gpr 3) value).advancePC
  let s6 := (s5.setMem (s.mem.write64 (outputPtr s) value)).advancePC
  let s7 := (s6.writeReg64 (.gpr 0) 0).advancePC
  let t := s7.setPC (s.readReg64 (.gpr 30))
  have h0 : (program base).evalInst instructions[0] s = s1 := by
    simpa [s1, instructions, input, index, indexPtr] using
      Quic.Rd8.ARM64.wordLoad base s 3 1 0 (by simpa [indexPtr] using e.inputReadable)
  have h1 : (program base).evalInst instructions[1] s1 = s2 := by
    have allowed : s1.mem.canRead (s1.readReg64 (.gpr 0) + 0) 8 = true := by
      simpa [s1, tablePtr, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
        using e.tableReadable
    simpa [instructions, s2, table, input, s1, tablePtr, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write] using Quic.Rd8.ARM64.wordLoad base s1 4 0 0 allowed
  have h2 : (program base).evalInst instructions[2] s2 = s3 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      s3, s2, s1, five, noCarryAdd, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  have h3 : (program base).evalInst instructions[3] s3 = s4 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      s4, s3, s2, s1, eleven, noCarryAdd, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  have h4 : (program base).evalInst instructions[4] s4 = s5 := by
    have computed : table + (eleven <<< (5 : Nat)) = value := by
      rw [show (eleven <<< (5 : Nat)) = index * 352 from scaled index, BitVec.add_comm]
      exact arithmetic (input s)
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      s5, s4, s3, s2, s1, noCarryAdd, computed, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  have h5 : (program base).evalInst instructions[5] s5 = s6 := by
    have allowed : s5.mem.canWrite (s5.readReg64 (.gpr 2) + 0) 8 = true := by
      simpa [s5, s4, s3, s2, s1, outputPtr, State.readReg64, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write] using e.outputWritable
    have effect := Quic.Rd8.ARM64.wordStore base s5 3 2 0 allowed
    simpa [instructions, s6, s5, s4, s3, s2, s1, outputPtr, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, RegFile.read, RegFile.write] using effect
  have h6 : (program base).evalInst instructions[6] s6 = s7 := rfl
  have h7 : (program base).evalInst instructions[7] s7 = t := rfl
  have imageOut := stableImage value e.code e.outputCode
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (indexPtr s,8), none), (base + 4, some (tablePtr s,8), none),
       (base + 8, none, none), (base + 12, none, none), (base + 16, none, none),
       (base + 20, none, some (outputPtr s,8)), (base + 24, none, none),
       (base + 28, none, none)] := by cases os <;> simp [Registered.trace, registered, OS.profile, base]
  refine ⟨t, ?_, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt ⟨0, by decide⟩ e.code e.running ?_ ?_ h0 ?_
    next => simp [State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨1, by decide⟩ e.code e.running ?_ ?_ h1 ?_
    next => simp [s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨2, by decide⟩ e.code e.running ?_ ?_ h2 ?_
    next => simp [s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨3, by decide⟩ e.code e.running ?_ ?_ h3 ?_
    next => simp [s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨4, by decide⟩ e.code e.running ?_ ?_ h4 ?_
    next => simp [s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨5, by decide⟩ e.code e.running ?_ ?_ h5 ?_
    next => simp [s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨6, by decide⟩ imageOut e.running ?_ ?_ h6 ?_
    next => simp [s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
    refine fetchedAt ⟨7, by decide⟩ imageOut e.running ?_ ?_ h7 (.done _)
    next => simp [s7, s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    next => simp [s7, s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc, observe, instructions, indexPtr, tablePtr, outputPtr]
  · refine ⟨rfl, ?_, ?_⟩
    · intro a apart
      change (s.mem.write64 (outputPtr s) value).read8 a = s.mem.read8 a
      simp only [Memory.read8, stableCell s.mem (outputPtr s) a value apart]
    · intro i hi
      exact congrArg some (wordByte s.mem (outputPtr s) value i hi)
  · simp [registered, t, s7, s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, e.link, e.running, ambient]
    refine ⟨e.link, ?_⟩
    intro i h0 h3 h4 h5
    simp [h0, h3, h4, h5]

private theorem replay (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  obtain ⟨t,run,post⟩ := replayAt os load s e
  exact ⟨t,⟨by cases os <;> rfl,run.forget⟩,post⟩

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched
  · exact replay os
  · intro load s left right a b h₁ h₂
    exact (unique h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)).1
  · intro load s events t entry actual
    obtain ⟨u, expected, _⟩ := replay os load s entry
    exact (unique actual.2 expected.2 (actual.1.trans expected.1.symm)).2
  · intro load s entry
    apply Registered.footprint_from_extents
    cases os <;> exact entry.codeExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamAt.ARM64

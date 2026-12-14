import Expected.QuicWakeAtARM64
import Proofs.QuicWakeAtContract
import Proofs.QuicRd8ARM64

namespace Quic.WakeAt.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (Fetched observe stableCell stableAll)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 0),
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0,
   .bCond .CS 8,
   .str .X64 (.gpr 9) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem image_matches : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image .linuxArm := by
  decide +kernel

private theorem fetchedAt {base : Address} {s t u : State} {events : List Registered.TraceEvent}
    {event : Registered.TraceEvent} (i : Fin words.length) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observe s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t events u) :
    Fetched (program base) s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running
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
    (apart : ∀ i j, i < 28 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 7 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem read64_write64 (m : Memory) (a x : Address) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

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

private def compareFlags (a b : Address) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem compareCarry (a b : Address) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem replay (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let s1 := (s.writeReg64 (.gpr 9) (input s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 10) (current s)).advancePC
  let s3 := (s2.setPState (compareFlags (input s) (current s))).advancePC
  let storeState := s3.advancePC
  let mem := if input s < current s then s.mem.write64 (outputPtr s) (input s) else s.mem
  let s5 := (s3.setMem mem).setPC (base + 20)
  let s6 := (s5.writeReg64 (.gpr 0) 0).advancePC
  let t := s6.setPC (s.readReg64 (.gpr 30))
  have h0 : (program base).evalInst instructions[0] s = s1 := by
    simpa [s1, instructions, input, inputPtr] using
      Quic.Rd8.ARM64.wordLoad base s 9 0 0 (by simpa [inputPtr] using e.inputReadable)
  have h1 : (program base).evalInst instructions[1] s1 = s2 := by
    have allowed : s1.mem.canRead (s1.readReg64 (.gpr 1) + 0) 8 = true := by
      simpa [s1, outputPtr, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using e.outputReadable
    simpa [instructions, s2, s1, current, outputPtr, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write] using Quic.Rd8.ARM64.wordLoad base s1 10 1 0 allowed
  have h2 : (program base).evalInst instructions[2] s2 = s3 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64,
      s3, s2, s1, State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPState, RegFile.read, RegFile.write]
  have h3 : (program base).evalInst instructions[3] s3 =
      if input s < current s then storeState else s5 := by
    change (program base).evalInst (.bCond .CS 8) s3 = _
    have flags : s3.pstate = compareFlags (input s) (current s) := rfl
    simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, decide_eq_true_eq]
    by_cases h : input s < current s
    · simp [h, storeState, Nat.not_le_of_gt (show (input s).toNat < (current s).toNat from h)]
    · have ge : (current s).toNat ≤ (input s).toNat := Nat.le_of_not_gt h
      have pc : s3.pc = base + 12 := by
        change s.pc + 4 + 4 + 4 = _
        rw [e.pc]
        simp [BitVec.add_assoc, base]
      simp only [ge, if_true, if_neg h]
      change s3.setPC (s3.pc + 8) = (s3.setMem mem).setPC (base + 20)
      rw [pc]
      have same : mem = s3.mem := if_neg h
      rw [same]
      simp [State.setMem, BitVec.add_assoc]
  have h4 (h : input s < current s) : (program base).evalInst instructions[4] storeState = s5 := by
    change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 1) 0)) storeState = s5
    have allowed : storeState.mem.canWrite (storeState.readReg64 (.gpr 1) + 0) 8 = true := by
      simpa [outputPtr] using e.outputWritable
    change (Quic.Rd8.ARM64.program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 1) 0)) storeState = s5
    rw [Quic.Rd8.ARM64.wordStore base storeState 9 1 0 allowed]
    have address : storeState.readReg64 (.gpr 1) = outputPtr s := rfl
    have data : storeState.readReg64 (.gpr 9) = input s := rfl
    rw [address, data, show outputPtr s + 0 = outputPtr s by simp]
    have pc : storeState.pc + 4 = base + 20 := by
      change s.pc + 4 + 4 + 4 + 4 + 4 = _
      rw [e.pc]
      simp [BitVec.add_assoc, base]
    have write : storeState.mem.write64 (outputPtr s) (input s) = mem :=
      (if_pos h).symm
    rw [write]
    change ((storeState.setMem mem).setPC (storeState.pc + 4)) = _
    rw [pc]
    rfl
  have h5 : (program base).evalInst instructions[5] s5 = s6 := by
    change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s5 =
      (s5.writeReg64 (.gpr 0) 0).advancePC
    rfl
  have h6 : (program base).evalInst instructions[6] s6 = t := by
    change (program base).evalInst (.ret (.gpr 30)) s6 = t
    rfl
  have imageOut : HasImage base mem := by
    unfold mem
    split
    · exact stableImage _ e.code e.outputCode
    · exact e.code
  have suffix : Fetched (program base) s5 [(base + 20, none, none), (base + 24, none, none)] t := by
    refine fetchedAt ⟨5, by decide⟩ imageOut e.running rfl rfl h5 ?_
    refine fetchedAt ⟨6, by decide⟩ imageOut e.running ?_ ?_ h6 (.done _)
    · simp [s6, s5, State.writeReg64, State.writeReg, State.advancePC, State.setPC, BitVec.add_assoc]
    · simp [s6, s5, State.writeReg64, State.writeReg, State.advancePC, State.setPC, BitVec.add_assoc,
        observe, instructions]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (inputPtr s,8), none), (base + 4, some (outputPtr s,8), none),
       (base + 8, none, none), (base + 12, none, none)] ++
      (if input s < current s then [(base + 16, none, some (outputPtr s,8))] else []) ++
      [(base + 20, none, none), (base + 24, none, none)] := by
    cases os <;> by_cases h : input s < current s <;> simp [trace, registered, OS.profile, base, h]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    split <;> rfl
  · rw [traceEq]
    refine fetchedAt ⟨0, by decide⟩ e.code e.running (by simpa [base] using e.pc) ?_ h0 ?_
    · simp [base, e.pc, observe, instructions, inputPtr]
    refine fetchedAt ⟨1, by decide⟩ e.code e.running ?_ ?_ h1 ?_
    · simp [s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base]
    · simp [s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64,
        RegFile.read, RegFile.write, e.pc, base, observe, instructions, outputPtr]
    refine fetchedAt ⟨2, by decide⟩ e.code e.running ?_ ?_ h2 ?_
    · simp [s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base, BitVec.add_assoc]
    · simp [s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, base,
        BitVec.add_assoc, observe, instructions]
    refine fetchedAt ⟨3, by decide⟩ e.code e.running ?_ ?_ h3 ?_
    · simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, State.writeReg,
        e.pc, base, BitVec.add_assoc]
    · simp [s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64, State.writeReg,
        e.pc, base, BitVec.add_assoc, observe, instructions]
    by_cases early : input s < current s
    · simp only [if_pos early, List.singleton_append]
      refine fetchedAt ⟨4, by decide⟩ e.code e.running ?_ ?_ (h4 early) suffix
      · simp [storeState, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
          State.writeReg, e.pc, base, BitVec.add_assoc]
      · simp [storeState, s3, s2, s1, State.advancePC, State.setPC, State.setPState, State.writeReg64,
          State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, base, BitVec.add_assoc,
          observe, instructions, outputPtr, Arm64.evalAddrMode]
    · simpa only [if_neg early, List.nil_append] using suffix
  · change mem = (if input s < current s then s.mem.write64 (outputPtr s) (deadline (input s) (current s)) else s.mem) ∧
      (∀ a, (∀ i, i < 8 → a ≠ outputPtr s + BitVec.ofNat 64 i) → mem.read8 a = s.mem.read8 a) ∧
      mem.read64 (outputPtr s) = deadline (input s) (current s)
    rw [deadline_cases]
    by_cases early : input s < current s
    · simp only [early, if_true, mem]
      refine ⟨True.intro, ?_, read64_write64 _ _ _⟩
      intro address outside
      simpa only [Memory.read8, stableCell s.mem (outputPtr s) address (input s) outside]
    · simp only [early, if_false, mem]
      exact ⟨True.intro, fun _ _ => True.intro, rfl⟩
  · refine ⟨e.link, rfl, e.running, ?_, rfl⟩
    intro i h0 h9 h10
    simp [t, s6, s5, s3, s2, s1, State.writeReg64, State.writeReg, State.advancePC,
      State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, h0, h9, h10,
      show i ≠ 0#5 from h0, show i ≠ 9#5 from h9, show i ≠ 10#5 from h10]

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

end Quic.WakeAt.ARM64

import Expected.QuicSetLossTimerARM64
import Proofs.QuicSpaceARM64

namespace Quic.SetLossTimer.SpaceARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
open Quic.SetLossTimer.ARM64 (SpaceCoreExpected)
open Quic.Space.ARM64 (words program HasImage inputPtr outputPtr input ambient)
open Quic.Rd8.ARM64 (Fetched observe stableCell stableAll)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
set_option maxHeartbeats 7000000

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0),
   .moveWide .W64 .MOVZ (.gpr 2) 496 0,
   .dataProc3 .W64 .MADD (.gpr 0) (.gpr 0) (.gpr 2) .xzr,
   .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 344 false,
   .str .X64 (.gpr 0) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

private theorem image_decodes : words.map decode = instructions.map some :=
  Quic.Space.ARM64.image_decodes

private theorem fetchedAt {base : Address} {s t u : State} {events : List Quic.Space.Registered.TraceEvent}
    {event : Quic.Space.Registered.TraceEvent} (i : Fin words.length) (loaded : HasImage base s.mem)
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

private theorem noCarryAdd (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

theorem core_registers :
  ∀ base s, Quic.SetLossTimer.ARM64.SpaceCoreEntry base s →
    ∃ t, Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program base) s (Quic.SetLossTimer.ARM64.spaceTrace base s) t ∧
      t.mem = s.mem.write64 (Quic.PTOPeriod.ARM64.ptr s 1) (Quic.Space.Registered.result (Quic.Space.ARM64.input s)) ∧
      t.pc = Quic.PTOPeriod.ARM64.ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ Quic.PTOPeriod.ARM64.ptr t 0 = 0 ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → Quic.PTOPeriod.ARM64.ptr t i = Quic.PTOPeriod.ARM64.ptr s i) ∧
      Quic.Space.ARM64.ambient t = Quic.Space.ARM64.ambient s ∧ t.regs.read 31 = s.regs.read 31 := by
  intro base s e
  let value := Quic.Space.Registered.result (input s)
  let s1 := (s.writeReg64 (.gpr 0) (input s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 2) 496).advancePC
  let s3 := (s2.writeReg64 (.gpr 0) (input s * 496)).advancePC
  let s4 := (s3.writeReg64 (.gpr 0) value).advancePC
  let s5 := (s4.setMem (s.mem.write64 (outputPtr s) value)).advancePC
  let s6 := (s5.writeReg64 (.gpr 0) 0).advancePC
  let t := s6.setPC (s.readReg64 (.gpr 30))
  have h0 : (program base).evalInst instructions[0] s = s1 := by
    simpa [s1, instructions, input, inputPtr] using
      Quic.Rd8.ARM64.wordLoad base s 0 0 0 (by simpa [inputPtr] using e.inputReadable)
  have h1 : (program base).evalInst instructions[1] s1 = s2 := rfl
  have h2 : (program base).evalInst instructions[2] s2 = s3 := by
    simp [instructions, Program.evalInst, execInstWithSvc, s3, s2, s1,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  have h3 : (program base).evalInst instructions[3] s3 = s4 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, s4, s3,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, noCarryAdd, value, ← Quic.Space.Registered.arithmetic _ e.validIndex]
  have h4 : (program base).evalInst instructions[4] s4 = s5 := by
    have allowed : s4.mem.canWrite (s4.readReg64 (.gpr 1) + 0) 8 = true := by
      simpa [s4, s3, s2, s1, outputPtr, State.readReg64, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write] using e.outputWritable
    have effect := Quic.Rd8.ARM64.wordStore base s4 0 1 0 allowed
    simpa [instructions, s5, s4, s3, s2, s1, outputPtr, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, RegFile.read, RegFile.write] using effect
  have h5 : (program base).evalInst instructions[5] s5 = s6 := rfl
  have h6 : (program base).evalInst instructions[6] s6 = t := rfl
  have imageOut := stableImage value e.code (fun i j hi hj => e.outputCode i hi j hj)
  refine ⟨t, ?_, rfl, rfl, rfl, e.running, rfl, ?_, rfl, rfl⟩
  · change Fetched (program base) s
      [(base, some (inputPtr s, 8), none), (base + 4, none, none), (base + 8, none, none),
        (base + 12, none, none), (base + 16, none, some (outputPtr s, 8)),
        (base + 20, none, none), (base + 24, none, none)] t
    refine fetchedAt ⟨0, by decide⟩ e.code e.running ?_ ?_ h0 ?_
    next => simp [e.pc]
    next => simp [e.pc, observe, instructions, inputPtr]
    refine fetchedAt ⟨1, by decide⟩ e.code e.running ?_ ?_ h1 ?_
    next => simp [s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc]
    next => simp [s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, observe, instructions]
    refine fetchedAt ⟨2, by decide⟩ e.code e.running ?_ ?_ h2 ?_
    next => simp [s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
    next => simp [s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc, observe, instructions]
    refine fetchedAt ⟨3, by decide⟩ e.code e.running ?_ ?_ h3 ?_
    next => simp [s3, s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
    next => simp [s3, s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc, observe, instructions]
    refine fetchedAt ⟨4, by decide⟩ e.code e.running ?_ ?_ h4 ?_
    next => simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
    next => simp [s4, s3, s2, s1, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, observe, instructions, outputPtr]
    refine fetchedAt ⟨5, by decide⟩ imageOut e.running ?_ ?_ h5 ?_
    next => simp [s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
    next => simp [s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc, observe, instructions]
    refine fetchedAt ⟨6, by decide⟩ imageOut e.running ?_ ?_ h6 (.done _)
    next => simp [s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
    next => simp [s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC, State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc, observe, instructions]
  · intro i h0 h2
    change i ≠ 0#5 at h0
    change i ≠ 2#5 at h2
    simp [t, s6, s5, s4, s3, s2, s1, State.setMem, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, State.readReg64, Quic.PTOPeriod.ARM64.ptr,
      RegFile.read, RegFile.write, h0, h2]

theorem core_equal : SpaceCoreExpected := by
  intro base s e
  obtain ⟨t,run,mem,pc,sp,active,status,regs,env,_⟩ := core_registers base s e
  exact ⟨t,run,mem,pc,sp,active,status,regs,env⟩

end Quic.SetLossTimer.SpaceARM64

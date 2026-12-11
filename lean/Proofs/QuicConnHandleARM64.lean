import Expected.QuicConnHandleARM64
import Proofs.QuicConnHandleContract
import Proofs.QuicRd8ARM64

namespace Quic.ConnHandle.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (stableCell stableAll)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 0) 912),
   .addSubShift .W64 .SUB (.gpr 7) (.gpr 1) (.gpr 0) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 6) (.gpr 7) (.gpr 6) .LSL 0,
   .ldr .W32 .W32 false (.gpr 5) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 8) 0xa01b 0,
   .moveWide .W64 .MOVK (.gpr 8) 1 16,
   .dataProc3 .W64 .MADD (.gpr 6) (.gpr 6) (.gpr 8) .xzr,
   .bitfield .W64 .UBFM (.gpr 6) (.gpr 6) 28 63,
   .bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 32 31,
   .logicalShift .W64 .ORR (.gpr 6) (.gpr 6) (.gpr 5) .LSL 0,
   .str .X64 (.gpr 6) (.Offset (.gpr 2) 0),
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
    (apart : ∀ i j, i < 52 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 13 := i.isLt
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

private theorem subCarry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)


private theorem shiftRight (word : Address) :
    evalBitfield .W64 .UBFM word word 28 63 = word >>> (28 : Nat) := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

private theorem shiftLeft (word : Address) :
    evalBitfield .W64 .UBFM word word 32 31 = word <<< (32 : Nat) := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

private theorem replay (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let a := (input s).slot
  let b := (input s).table
  let g := (input s).generation.zeroExtend 64
  let delta := a - b
  let s1 := (s.writeReg64 (.gpr 6) (b)).advancePC
  let s2 := (s1.writeReg64 (.gpr 7) (a)).advancePC
  let s3 := (s2.writeReg64 (.gpr 6) (delta)).advancePC
  let s4 := (s3.writeReg64 (.gpr 5) (g)).advancePC
  let s5 := (s4.writeReg64 (.gpr 8) (40987)).advancePC
  let s6 := (s5.writeReg64 (.gpr 8) (106523)).advancePC
  let s7 := (s6.writeReg64 (.gpr 6) (delta * 106523)).advancePC
  let s8 := (s7.writeReg64 (.gpr 6) ((delta * 106523) >>> (28 : Nat))).advancePC
  let s9 := (s8.writeReg64 (.gpr 5) (g <<< (32 : Nat))).advancePC
  let s10 := (s9.writeReg64 (.gpr 6) (((delta * 106523) >>> (28 : Nat)) ||| (g <<< (32 : Nat)))).advancePC
  let s11 := (s10.setMem (s.mem.write64 (outputPtr s) (input s).word)).advancePC
  let s12 := (s11.writeReg64 (.gpr 0) 0).advancePC
  let t := s12.setPC (s.readReg64 (.gpr 30))
  have wordEq : (((delta * 106523) >>> (28 : Nat)) ||| (g <<< (32 : Nat))) = (input s).word := by
    obtain ⟨layout, _⟩ := e.layout
    exact packed (input s) layout
  have h0 : (program load.actualEntry).evalInst instructions[0] s = s1 := by
    exact Quic.Rd8.ARM64.wordLoad load.actualEntry s 6 0 912 e.tableReadable
  have h1 : (program load.actualEntry).evalInst instructions[1] s1 = s2 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, evalAddSub,
      shiftVal, shift64, subCarry, a, input, statePtr, generationPtr]
  have h2 : (program load.actualEntry).evalInst instructions[2] s2 = s3 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3,
      evalAddSub, shiftVal, shift64, subCarry, delta]
  have h3 : (program load.actualEntry).evalInst instructions[3] s3 = s4 := by
    have allowed : s.mem.canRead (s.regs.regs 1#5) 4 = true := e.generationReadable
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4,
      execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, MemWidth.bytes, g,
      input, generationPtr, allowed]
  have h4 : (program load.actualEntry).evalInst instructions[4] s4 = s5 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5]
  have h5 : (program load.actualEntry).evalInst instructions[5] s5 = s6 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6]
  have h6 : (program load.actualEntry).evalInst instructions[6] s6 = s7 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7]
  have h7 : (program load.actualEntry).evalInst instructions[7] s7 = s8 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7, s8, shiftRight]
  have h8 : (program load.actualEntry).evalInst instructions[8] s8 = s9 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, shiftLeft]
  have h9 : (program load.actualEntry).evalInst instructions[9] s9 = s10 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, s10, evalLogical, shiftVal, shift64]
  have h10 : (program load.actualEntry).evalInst instructions[10] s10 = s11 := by
    have allowed : s10.mem.canWrite (s10.readReg64 (.gpr 2) + 0) 8 = true := by
      simpa [outputPtr, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
        State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
        s10] using e.outputWritable
    have w : s10.readReg64 (.gpr 6) = (input s).word := wordEq
    have h := Quic.Rd8.ARM64.wordStore load.actualEntry s10 6 2 0 allowed
    rw [w] at h
    simpa [instructions, outputPtr, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11] using h
  have h11 : (program load.actualEntry).evalInst instructions[11] s11 = s12 := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, s10, s11, s12]
  have h12 : (program load.actualEntry).evalInst instructions[12] s12 = t := by
    simp [instructions, Program.evalInst, execInstWithSvc, State.setMem, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, s10, s11, s12, t]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(load.actualEntry, some (tablePtr s,8), none),
       (load.actualEntry + 4, none, none),
       (load.actualEntry + 8, none, none),
       (load.actualEntry + 12, some (generationPtr s,4), none),
       (load.actualEntry + 16, none, none),
       (load.actualEntry + 20, none, none),
       (load.actualEntry + 24, none, none),
       (load.actualEntry + 28, none, none),
       (load.actualEntry + 32, none, none),
       (load.actualEntry + 36, none, none),
       (load.actualEntry + 40, none, some (outputPtr s,8)),
       (load.actualEntry + 44, none, none),
       (load.actualEntry + 48, none, none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, widths, List.range_succ]
  have imageOut := stableImage (input s).word e.code e.outputCode
  refine ⟨t, ⟨by rw [traceEq]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt ⟨0, by decide⟩ e.code e.running ?_ ?_ h0 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, tablePtr, generationPtr, statePtr,
      outputPtr]
    refine fetchedAt ⟨1, by decide⟩ e.code e.running ?_ ?_ h1 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, tablePtr, generationPtr,
      statePtr, outputPtr]
    refine fetchedAt ⟨2, by decide⟩ e.code e.running ?_ ?_ h2 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, tablePtr, generationPtr,
      statePtr, outputPtr]
    refine fetchedAt ⟨3, by decide⟩ e.code e.running ?_ ?_ h3 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, tablePtr, generationPtr,
      statePtr, outputPtr]
    refine fetchedAt ⟨4, by decide⟩ e.code e.running ?_ ?_ h4 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, tablePtr,
      generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨5, by decide⟩ e.code e.running ?_ ?_ h5 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, tablePtr,
      generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨6, by decide⟩ e.code e.running ?_ ?_ h6 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, tablePtr,
      generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨7, by decide⟩ e.code e.running ?_ ?_ h7 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, tablePtr,
      generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨8, by decide⟩ e.code e.running ?_ ?_ h8 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8,
      tablePtr, generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨9, by decide⟩ e.code e.running ?_ ?_ h9 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      tablePtr, generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨10, by decide⟩ e.code e.running ?_ ?_ h10 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, tablePtr, generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨11, by decide⟩ imageOut e.running ?_ ?_ h11 ?_
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11, tablePtr, generationPtr, statePtr, outputPtr]
    refine fetchedAt ⟨12, by decide⟩ imageOut e.running ?_ ?_ h12 (.done _)
    next => simp [e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
    next => simp [observe, instructions, e.pc, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11, s12, tablePtr, generationPtr, statePtr, outputPtr]
  · simp only [Machine.Output, registered]
    refine ⟨rfl, ?_, ?_⟩
    · intro addr apart
      change (s.mem.write64 (outputPtr s) (input s).word).read8 addr = s.mem.read8 addr
      simp only [Memory.read8, stableCell s.mem (outputPtr s) addr (input s).word apart]
    · intro i hi
      exact congrArg some (wordByte s.mem (outputPtr s) (input s).word i hi)
  · refine ⟨e.link, rfl, e.running, ?_, rfl⟩
    intro i not0 not5 not6 not7 not8
    change i ≠ 0#5 at not0
    change i ≠ 5#5 at not5
    change i ≠ 6#5 at not6
    change i ≠ 7#5 at not7
    change i ≠ 8#5 at not8
    simp [t, State.setMem, State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
      RegFile.read, RegFile.write, BitVec.add_assoc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, not0, not5, not6,
      not7, not8, Ne.symm not0, Ne.symm not5, Ne.symm not6, Ne.symm not7, Ne.symm not8]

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

end Quic.ConnHandle.ARM64

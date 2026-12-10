import Std.Tactic.BVDecide
import Requirements.QuicNonceARM64
import Proofs.QuicNonceReference

namespace Quic.Nonce.ARM64
open Arm64
open Quic.Vlen.ARM64 (Observation observe run)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

private def instructions : List Instr :=
  [.ldr .W64 .W64 false .x3 (.Offset .x0 16),
   .ldr .W32 .W32 false .x4 (.Offset .x0 24),
   .ldr .W64 .W64 false .x5 (.Offset .x1 0),
   .dataProc1 .W64 .REV .x5 .x5,
   .logicalShift .W64 .EOR .x3 .x3 .x5 .LSL 32,
   .bitfield .W64 .UBFM .x6 .x5 32 63,
   .logicalShift .W32 .EOR .x4 .x4 .x6 .LSL 0,
   .str .X64 .x3 (.Offset .x2 0), .str .W32 .x4 (.Offset .x2 8),
   .str .W32 .xzr (.Offset .x2 12), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

private theorem decode_words : words.map decode = instructions.map some := by decide +kernel

private theorem open_site (base : BitVec 64) (s : State) (i : Fin 12) (n : Nat)
    (running : s.status = .Running) (image : HasImage base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    run (program base) (n + 1) s =
      ((run (program base) n ((program base).evalInst instructions[i.val] s)).map
        (fun (t, trace) => (t, observe instructions[i.val] s ++ trace))) := by
  obtain ⟨aligned, executable, word⟩ := image i
  have decodes : decode words[i.val] = some instructions[i.val] := by
    have site := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_words
    dsimp only at site
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at site
    exact Option.some.inj site
  have fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val] := by
    rw [pc]
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
    rfl
  simp only [run, running, if_true, fetched]
  change (run (program base) n ((program base).evalInst instructions[i.val] s)).bind _ = _
  cases run (program base) n ((program base).evalInst instructions[i.val] s) <;> rfl

private def reverse (s : State) : BitVec 64 := rev64 (number s).toBitVec
private def low (s : State) : BitVec 64 :=
  s.mem.read64 (s.readReg64 .x0 + 16) ^^^ (reverse s <<< 32)
private def high (s : State) : BitVec 32 :=
  s.mem.read32 (s.readReg64 .x0 + 24) ^^^ (reverse s >>> 32).setWidth 32

private def modelStep (s : State) (i : Nat) (t : State) : State :=
  match i with
  | 0 => (t.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x0 + 16))).advancePC
  | 1 => (t.writeReg64 .x4 ((s.mem.read32 (s.readReg64 .x0 + 24)).setWidth 64)).advancePC
  | 2 => (t.writeReg64 .x5 (number s).toBitVec).advancePC
  | 3 => (t.writeReg64 .x5 (reverse s)).advancePC
  | 4 => (t.writeReg64 .x3 (low s)).advancePC
  | 5 => (t.writeReg64 .x6 (reverse s >>> 32)).advancePC
  | 6 => (t.writeReg64 .x4 ((high s).setWidth 64)).advancePC
  | 7 => (t.setMem (t.mem.write64 (s.readReg64 .x2) (low s))).advancePC
  | 8 => (t.setMem (t.mem.write32 (s.readReg64 .x2 + 8) (high s))).advancePC
  | 9 => (t.setMem (t.mem.write32 (s.readReg64 .x2 + 12) 0)).advancePC
  | 10 => (t.writeReg64 .x0 0).advancePC
  | _ => t.setPC (s.readReg64 .lr)

private def prefixState (s : State) : Nat → State
  | 0 => s
  | n + 1 => modelStep s n (prefixState s n)

private theorem perm_write (m : Memory) (p q : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    simp only [Memory.perm, Memory.rawPerm, Memory.write8]
    cases m.cells p with
    | none => rfl
    | some c =>
      obtain ⟨perm, byte⟩ := c
      cases perm <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, h]

private theorem canWrite_write (m : Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite q n = m.canWrite q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    unfold Memory.canWrite at ih ⊢
    simp only [Memory.allPerm, perm_write, ih]

private theorem canWrite_word32 (m : Memory) (p q : BitVec 64) (word : BitVec 32) (n : Nat) :
    (m.write32 p word).canWrite q n = m.canWrite q n := by
  simp only [Memory.write32, canWrite_write]

private theorem canWrite_word64 (m : Memory) (p q : BitVec 64) (word : BitVec 64) (n : Nat) :
    (m.write64 p word).canWrite q n = m.canWrite q n := by
  simp only [Memory.write64, canWrite_write]

private theorem shiftBits (old v : BitVec 64) :
    evalBitfield .W64 .UBFM old v 32 63 = v >>> 32 := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [evalBitfield, eq]

private theorem next (base : BitVec 64) (s : State) (e : Entry base s) (i : Fin 12) :
    (program base).evalInst instructions[i.val] (prefixState s i.val) =
      prefixState s (i.val + 1) := by
  have hr := e.readKeysLow
  have hr' := e.readKeysHigh
  have hp := e.readNumber
  have hw := e.writeLow
  have hw' := e.writeHigh
  have hw'' := e.writePadding
  change s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true at hr
  change s.mem.canRead (s.regs.regs 0#5 + 24#64) 4 = true at hr'
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at hp
  change s.mem.canWrite (s.regs.regs 2#5) 8 = true at hw
  change s.mem.canWrite (s.regs.regs 2#5 + 8#64) 4 = true at hw'
  change s.mem.canWrite (s.regs.regs 2#5 + 12#64) 4 = true at hw''
  have bound := i.isLt
  obtain ⟨i, hi⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [instructions, prefixState, modelStep, Program.evalInst, execInstWithSvc,
      execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, Memory.readSized, Memory.writeSized,
      State.writeReg, State.readReg, State.readReg32, State.readReg64, State.writeReg64,
      State.writeReg32, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
      shiftVal, shift64, shift32, evalLogical, shiftBits, reverse, low, high, number,
      hr, hr', hp, hw, hw', hw'', canWrite_word32, canWrite_word64]

private theorem cells32 (m : Memory) (p : BitVec 64) (v : BitVec 32) (a : BitVec 64)
    (apart : ∀ i, i < 4 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write32 p v).cells a = m.cells a := by
  have zero : a ≠ p := by simpa using apart 0 (by decide)
  simp [Memory.write32, Memory.write8, zero, apart 1 (by decide),
    apart 2 (by decide), apart 3 (by decide)]

private theorem cells64 (m : Memory) (p : BitVec 64) (v : BitVec 64) (a : BitVec 64)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p v).cells a = m.cells a := by
  have zero : a ≠ p := by simpa using apart 0 (by decide)
  simp [Memory.write64, Memory.write8, zero, apart 1 (by decide),
    apart 2 (by decide), apart 3 (by decide), apart 4 (by decide), apart 5 (by decide),
    apart 6 (by decide), apart 7 (by decide)]

private theorem outsideCells (s : State) (n : Nat) (a : BitVec 64)
    (apart : ∀ i, i < 16 → a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i) :
    (prefixState s n).mem.cells a = s.mem.cells a := by
  have h8 (i : Nat) (hi : i < 4) : a ≠ s.readReg64 .x2 + 8 + BitVec.ofNat 64 i := by
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (8 + i) (by omega)
  have h12 (i : Nat) (hi : i < 4) : a ≠ s.readReg64 .x2 + 12 + BitVec.ofNat 64 i := by
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (12 + i) (by omega)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixState]
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n ≥ 11 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|large
    case inr.inr.inr.inr.inr.inr.inr.inl =>
      exact (cells64 _ _ _ _ (fun i hi => apart i (by omega))).trans ih
    case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      exact (cells32 _ _ _ _ h8).trans ih
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      exact (cells32 _ _ _ _ h12).trans ih
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      exact ih
    all_goals exact ih

private theorem prefixImage (base : BitVec 64) (s : State) (e : Entry base s) (n : Nat) :
    HasImage base (prefixState s n).mem := by
  intro i
  obtain ⟨align, executable, word⟩ := e.image i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cell (j : Nat) (hj : j < 4) :
      (prefixState s n).mem.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    apply outsideCells
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.outputCode (4 * i.val + j) k (by have := i.isLt; change i.val < 12 at this; omega) hk
  have p0 : (prefixState s n).mem.cells a = s.mem.cells a := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  refine ⟨align, ?_, ?_⟩
  · change (prefixState s n).mem.canExec a 4 = true
    rw [← executable]
    change (prefixState s n).mem.canExec a 4 = s.mem.canExec a 4
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  · change (prefixState s n).mem.read32 a = words[i.val]
    rw [← word]
    change (prefixState s n).mem.read32 a = s.mem.read32 a
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]

private theorem prefix_pc_running (base : BitVec 64) (s : State) (e : Entry base s) (i : Fin 12) :
    (prefixState s i.val).status = .Running ∧ (prefixState s i.val).pc = base + BitVec.ofNat 64 (4 * i.val) := by
  obtain ⟨i, hi⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [prefixState, modelStep, State.advancePC, State.setPC, State.setMem, State.writeReg64,
      e.running, e.pc, BitVec.add_assoc] <;> rfl

private theorem site (base : BitVec 64) (s : State) (e : Entry base s) (i : Fin 12) (n : Nat) :
    run (program base) (n + 1) (prefixState s i.val) =
      ((run (program base) n (prefixState s (i.val + 1))).map
        (fun (t, trace) => (t, observe instructions[i.val] (prefixState s i.val) ++ trace))) := by
  have ⟨status, pc⟩ := prefix_pc_running base s e i
  rw [open_site base _ i n status (prefixImage base s e _) pc, next base s e i]

private theorem execution (base : BitVec 64) (s : State) (e : Entry base s) :
    run (program base) 12 s = some (prefixState s 12, expectedTrace base s) := by
  change run (program base) 12 (prefixState s 0) = _
  have step0 := site base s e (0 : Fin 12) 11
  change run (program base) 12 (prefixState s 0) =
    (run (program base) 11 (prefixState s 1)).map
      (fun x => (x.1, observe instructions[0] (prefixState s 0) ++ x.2)) at step0
  rw [step0]
  have step1 := site base s e (1 : Fin 12) 10
  change run (program base) 11 (prefixState s 1) =
    (run (program base) 10 (prefixState s 2)).map
      (fun x => (x.1, observe instructions[1] (prefixState s 1) ++ x.2)) at step1
  rw [step1]
  have step2 := site base s e (2 : Fin 12) 9
  change run (program base) 10 (prefixState s 2) =
    (run (program base) 9 (prefixState s 3)).map
      (fun x => (x.1, observe instructions[2] (prefixState s 2) ++ x.2)) at step2
  rw [step2]
  have step3 := site base s e (3 : Fin 12) 8
  change run (program base) 9 (prefixState s 3) =
    (run (program base) 8 (prefixState s 4)).map
      (fun x => (x.1, observe instructions[3] (prefixState s 3) ++ x.2)) at step3
  rw [step3]
  have step4 := site base s e (4 : Fin 12) 7
  change run (program base) 8 (prefixState s 4) =
    (run (program base) 7 (prefixState s 5)).map
      (fun x => (x.1, observe instructions[4] (prefixState s 4) ++ x.2)) at step4
  rw [step4]
  have step5 := site base s e (5 : Fin 12) 6
  change run (program base) 7 (prefixState s 5) =
    (run (program base) 6 (prefixState s 6)).map
      (fun x => (x.1, observe instructions[5] (prefixState s 5) ++ x.2)) at step5
  rw [step5]
  have step6 := site base s e (6 : Fin 12) 5
  change run (program base) 6 (prefixState s 6) =
    (run (program base) 5 (prefixState s 7)).map
      (fun x => (x.1, observe instructions[6] (prefixState s 6) ++ x.2)) at step6
  rw [step6]
  have step7 := site base s e (7 : Fin 12) 4
  change run (program base) 5 (prefixState s 7) =
    (run (program base) 4 (prefixState s 8)).map
      (fun x => (x.1, observe instructions[7] (prefixState s 7) ++ x.2)) at step7
  rw [step7]
  have step8 := site base s e (8 : Fin 12) 3
  change run (program base) 4 (prefixState s 8) =
    (run (program base) 3 (prefixState s 9)).map
      (fun x => (x.1, observe instructions[8] (prefixState s 8) ++ x.2)) at step8
  rw [step8]
  have step9 := site base s e (9 : Fin 12) 2
  change run (program base) 3 (prefixState s 9) =
    (run (program base) 2 (prefixState s 10)).map
      (fun x => (x.1, observe instructions[9] (prefixState s 9) ++ x.2)) at step9
  rw [step9]
  have step10 := site base s e (10 : Fin 12) 1
  change run (program base) 2 (prefixState s 10) =
    (run (program base) 1 (prefixState s 11)).map
      (fun x => (x.1, observe instructions[10] (prefixState s 10) ++ x.2)) at step10
  rw [step10]
  have step11 := site base s e (11 : Fin 12) 0
  change run (program base) 1 (prefixState s 11) =
    (run (program base) 0 (prefixState s 12)).map
      (fun x => (x.1, observe instructions[11] (prefixState s 11) ++ x.2)) at step11
  rw [step11]
  simp [run, instructions, observe, expectedTrace, evalAddrMode, MemWidth.bytes, prefixState,
    modelStep, State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, e.pc, BitVec.add_assoc] <;> rfl

private theorem add_eq_add (p a b : BitVec 64) : (p + a = p + b) ↔ a = b := by bv_omega

private theorem output_correct (s : State) : Output s (prefixState s 12) := by
  intro i
  rw [show number s = UInt64.ofBitVec (number s).toBitVec by rfl, outputBits]
  obtain ⟨i, hi⟩ := i
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [prefixState, modelStep, State.advancePC, State.setPC, State.setMem, State.writeReg64,
      Memory.write64, Memory.write32, Memory.write8, Memory.read8,
      low, high, reverse, rev64, Memory.read64, Memory.read32,
      iv, BitVec.add_assoc, add_eq_add] <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro bit
     by_cases h : bit < 8
     · have choices : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨
           bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 := by omega
       rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
         simp (config := {decide := true}) only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
           BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
           BitVec.getLsbD_xor, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and,
           Bool.not_true, Bool.not_false, Bool.xor_false, Nat.reduceAdd, Nat.reduceSub,
           Nat.reduceLT, if_true, if_false, decide_true, decide_false] <;>
         (intro _
          repeat first
            | rw [BitVec.getLsbD_append]
            | rw [if_pos (by decide : _)]
            | rw [if_neg (by decide : ¬ _)]
            | rw [BitVec.getLsbD_extractLsb']
          all_goals rfl)
     · simp [BitVec.getLsbD_of_ge _ _ (show 8 ≤ bit by omega)])

private theorem abi_correct (s : State) (running : s.status = .Running) :
    ABI s (prefixState s 12) := by
  simp [ABI, prefixState, modelStep, State.advancePC, State.setPC, State.setMem, State.writeReg64,
    State.readReg64, RegFile.read, RegFile.write, running]
  intro index bound
  have isLt := index.isLt
  have neq (i : Nat) (hi : i < 19) : BitVec.ofNat 5 index.val ≠ BitVec.ofNat 5 i := by bv_omega
  simp [neq 0 (by decide), neq 3 (by decide), neq 4 (by decide), neq 5 (by decide), neq 6 (by decide)]

private theorem frame_correct (s : State) : Frame s (prefixState s 12) := by
  constructor
  · intro a apart
    unfold Memory.read8
    rw [outsideCells s 12 a apart]
  · intro a
    simp only [prefixState, modelStep, State.advancePC, State.setPC, State.setMem, State.writeReg64,
      Memory.write64, Memory.write32, perm_write]

theorem contract : Contract := by
  intro base s e
  exact ⟨prefixState s 12, execution base s e, output_correct s, frame_correct s, abi_correct s e.running⟩

theorem independent : PriorIndependent := by
  intro bs bt s t s' t' a b es et rs rt iv pn i
  obtain ⟨fs, hs, os, _, _⟩ := contract bs s es
  obtain ⟨ft, ht, ot, _, _⟩ := contract bt t et
  rw [rs] at hs
  rw [rt] at ht
  cases hs
  cases ht
  rw [os i, ot i, iv, pn]

theorem publicTrace : PublicTrace := by
  intro base s t es et keys pn output ret
  rw [execution base s es, execution base t et]
  simp [expectedTrace, keys, pn, output, ret]

theorem equal : EqualExpected := by
  unfold EqualExpected
  constructor <;> first | exact contract | exact independent | exact publicTrace
end Quic.Nonce.ARM64

#print axioms Quic.Nonce.ARM64.equal

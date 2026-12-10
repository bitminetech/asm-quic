import Expected.QuicMaskHeaderARM64
import Proofs.QuicMaskHeaderReference

namespace Quic.MaskHeader.ARM64

open Arm64

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

private def instruction (i : Fin words.length) : Instr :=
  (Arm64.decode words[i.val]).getD (.ret (.gpr 30))

theorem decoded (i : Fin words.length) :
    Arm64.decode words[i.val] = some (instruction i) := by decide +revert +kernel

private def addr (base : Word64) (offset : Nat) := base + BitVec.ofNat 64 offset

theorem fetchInstruction {base : Word64} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (addr base (4 * i.val)) = some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  simp only [addr, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
  rfl


private def ops : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 0),
   .bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 61 60,
   .moveWide .W64 .MOVZ (.gpr 11) 1 0,
   .dataProc2 .W64 .LSLV (.gpr 11) (.gpr 11) (.gpr 10),
   .addSubImm .W64 .SUB (.gpr 11) (.gpr 11) 1 false,
   .bitfield .W64 .UBFM (.gpr 11) (.gpr 11) 56 55,
   .bitfield .W64 .UBFM (.gpr 12) (.gpr 9) 3 63,
   .logicalImm .W64 .AND (.gpr 12) (.gpr 12) 16,
   .logicalImm .W64 .EOR (.gpr 12) (.gpr 12) 31,
   .logicalShift .W64 .ORR (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0,
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 2) 0),
   .logicalShift .W64 .AND (.gpr 11) (.gpr 11) (.gpr 10) .LSL 0,
   .logicalShift .W64 .EOR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 0) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

private theorem opAt (i : Fin words.length) : instruction i = ops[i.val]! := by
  decide +revert +kernel

private def loadAt (s : State) (i : Nat) : Option Access :=
  match i with
  | 0 => some (ptr s 0, 8)
  | 1 => some (ptr s 1, 8)
  | 11 => some (ptr s 2, 8)
  | _ => none

private def Readable (s : State) : Prop :=
  ∀ r : BitVec 5, r.toNat ≤ 2 → s.mem.canRead (ptr s r) 8 = true

private def CoreFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 4 ∧
  (∀ r : BitVec 5, r.toNat ≤ 8 ∨ 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

set_option linter.unusedSimpArgs false

local macro "solve_core_frame" : tactic => `(tactic|
  (simp [CoreFrame, observe, Program.evalInst, execInstWithSvc, State.advancePC,
    State.writeReg, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ptr,
    State.setPState, evalLogical, evalAddSub, ambient, loadAt, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, *]
   <;> intro r hr
   <;> (first | (intro h; bv_omega) | (split <;> (first | rfl | bv_omega)))))

private theorem coreFrame (base : Word64) (s : State) (i : Nat)
    (upper : i < 14) (readable : Readable s) :
    CoreFrame s ((program base).evalInst (ops[i]!) s) ∧
      observe s (ops[i]!) = (s.pc, loadAt s i, none) := by
  have h0 := readable 0 (by decide)
  have h1 := readable 1 (by decide)
  have h2 := readable 2 (by decide)
  change s.mem.canRead (s.regs.regs 0#5) 8 = true at h0
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at h1
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at h2
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases sites with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp only [ops, List.getElem!_cons_zero, List.getElem!_cons_succ] <;> solve_core_frame

private def coreTrace (base : Word64) (s : State) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => (addr base (4 * i), loadAt s i, none) :: coreTrace base s (i + 1) n

private def coreRun (base : Word64) (s : State) (i : Nat) : Nat → State
  | 0 => s
  | n + 1 => coreRun base ((program base).evalInst (ops[i]!) s) (i + 1) n

private theorem replayCore (base : Word64) (s : State) (i n : Nat) (ub : i + n ≤ 14)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base (4 * i)) (readable : Readable s) :
    let t := coreRun base s i n
    Fetched (program base) s (coreTrace base s i n) t ∧
    t.pc = addr base (4 * (i + n)) ∧ t.mem = s.mem ∧ t.status = .Running ∧
    (∀ r : BitVec 5, r.toNat ≤ 8 ∨ 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
    ambient t = ambient s := by
  induction n generalizing i s with
  | zero => exact ⟨.done _, pc, rfl, running, fun _ _ => rfl, rfl⟩
  | succ n ih =>
    let j : Fin words.length := ⟨i, by change i < 17; omega⟩
    let t := (program base).evalInst (ops[i]!) s
    obtain ⟨⟨sameMem, sameStatus, nextPC, regs, env⟩, event⟩ :=
      coreFrame base s i (by omega) readable
    have nip : t.pc = addr base (4 * (i + 1)) := by
      rw [nextPC, pc]
      simp [addr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    have samePtr (r : BitVec 5) (h : r.toNat ≤ 8 ∨ 13 ≤ r.toNat) : ptr t r = ptr s r := by
      simp only [ptr, State.readReg64]
      rw [show t.regs.read r = s.regs.read r from regs r h]
    have readable' : Readable t := by
      intro r hr
      rw [sameMem, samePtr r (.inl (by omega))]
      exact readable r hr
    obtain ⟨rest, finish, mem, live, reg, ambientState⟩ :=
      ih t (i + 1) (by omega) (sameMem ▸ image) (sameStatus.trans running) nip readable'
    have scheduled (j : Nat) : loadAt t j = loadAt s j := by
      simp [loadAt, samePtr (0#5) (by decide), samePtr (1#5) (by decide), samePtr (2#5) (by decide)]
    have trace (j k : Nat) : coreTrace base t j k = coreTrace base s j k := by
      induction k generalizing j with
      | zero => rfl
      | succ k ih => simp [coreTrace, scheduled, ih]
    rw [trace] at rest
    have fetched := fetchInstruction image j
    rw [opAt] at fetched
    change (program base).fetchMem s.mem (addr base (4 * i)) = some (ops[i]!) at fetched
    rw [← pc] at fetched
    have joined := Fetched.next running fetched rest
    refine ⟨?_, ?_, mem.trans sameMem, live, fun r h => (reg r h).trans (regs r h), ambientState.trans env⟩
    · simpa only [coreTrace, coreRun, event, pc] using joined
    · change (coreRun base t (i + 1) n).pc = _
      rw [finish]
      congr 2 <;> omega

private theorem stableCell (m : Memory) (p a value : Word64)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem stableAll {m n : Memory} (a : Word64) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

private theorem stableImage (base p : Word64) (m : Memory) (value : Word64) (loaded : HasImage base m)
    (apart : separate base (4 * words.length) p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := addr base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 17 := i.isLt
    exact apart (4 * i.val + j) k (by change _ < 68; omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem fetchedJoin {prog : Program} {s t u : State} {a b : List Event}
    (h : Fetched prog s a t) (h' : Fetched prog t b u) : Fetched prog s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')


private theorem replayEnd (base : Word64) (s : State) (image : HasImage base s.mem)
    (run : s.status = .Running) (pc : s.pc = addr base 56)
    (allowed : s.mem.canWrite (ptr s 0) 8 = true)
    (apart : separate base (4 * words.length) (ptr s 0) 8) :
    ∃ t, Fetched (program base) s [(addr base 56, none, some (ptr s 0, 8)),
      (addr base 60, none, none), (addr base 64, none, none)] t ∧
      t.pc = ptr s 30 ∧ t.status = .Running ∧ ptr t 0 = 0 ∧
      t.mem = s.mem.write64 (ptr s 0) (ptr s 9) ∧
      (∀ r : BitVec 5, r ≠ 0 → t.regs.read r = s.regs.read r) ∧ ambient t = ambient s := by
  let stored := (s.setMem (s.mem.write64 (ptr s 0) (ptr s 9))).advancePC
  let zeroed := (stored.writeReg64 (.gpr 0) 0).advancePC
  let returned := zeroed.setPC (ptr s 30)
  have afterStore : stored.pc = addr base 60 := by
    simp [stored, State.setMem, State.advancePC, pc, addr, BitVec.add_assoc]
  have afterZero : zeroed.pc = addr base 64 := by
    simp [zeroed, State.writeReg64, State.advancePC, afterStore, addr, BitVec.add_assoc]
  have image' : HasImage base stored.mem := stableImage base _ _ _ image apart
  have h0 := fetchInstruction image ⟨14, by decide⟩
  have h1 := fetchInstruction image' ⟨15, by decide⟩
  have h2 := fetchInstruction image' ⟨16, by decide⟩
  change (program base).fetchMem s.mem (addr base 56) =
    some (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0)) at h0
  change (program base).fetchMem stored.mem (addr base 60) =
    some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) at h1
  change (program base).fetchMem zeroed.mem (addr base 64) =
    some (.ret (.gpr 30)) at h2
  rw [← pc] at h0
  rw [← afterStore] at h1
  rw [← afterZero] at h2
  have permitted : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true := allowed
  have exec0 : (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0)) s = stored := by
    simp [stored, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, permitted, ptr]
  have exec1 : (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) stored = zeroed := rfl
  have exec2 : (program base).evalInst (.ret (.gpr 30)) zeroed = returned := rfl
  have e2 : Fetched (program base) zeroed [(addr base 64, none, none)] returned := by
    simpa only [observe, afterZero, exec2] using
      (Fetched.next (show zeroed.status = .Running from run) h2 (.done _))
  rw [← exec1] at e2
  have e1 : Fetched (program base) stored [(addr base 60, none, none), (addr base 64, none, none)] returned := by
    simpa only [observe, afterStore] using Fetched.next (show stored.status = .Running from run) h1 e2
  rw [← exec0] at e1
  refine ⟨returned, ?_, rfl, run, ?_, rfl, ?_, rfl⟩
  · simpa [observe, pc, ptr] using Fetched.next run h0 e1
  · simp [returned, zeroed, stored, ptr, State.setPC, State.advancePC,
      State.writeReg64, State.readReg64, State.setMem, RegFile.read, RegFile.write]
  · intro r h
    change r ≠ 0#5 at h
    simp [returned, zeroed, stored, State.setPC, State.advancePC, State.writeReg64,
      State.setMem, RegFile.read, RegFile.write, h]

private theorem subResult (x y : Word64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)



private theorem left3 (old word : Word64) :
    evalBitfield .W64 .UBFM old word 61 60 = word <<< (3 : Nat) := by
  simp (config := {decide := true}) [evalBitfield] <;> bv_decide

private theorem left8 (old word : Word64) :
    evalBitfield .W64 .UBFM old word 56 55 = word <<< (8 : Nat) := by
  simp (config := {decide := true}) [evalBitfield] <;> bv_decide

private theorem right3 (old word : Word64) :
    evalBitfield .W64 .UBFM old word 3 63 = word >>> (3 : Nat) := by
  simp (config := {decide := true}) [evalBitfield] <;> bv_decide

private theorem decrement (a : Word64) : (AddWithCarry64 a (18446744073709551614#64) true).1 = a - 1 := by
  simpa using subResult a (1#64)

private theorem bodyValue (base : Word64) (s : State)
    (allowed : Readable s) (valid : ValidWidth (wordAt s 1)) :
    ptr (coreRun base s 0 14) 9 = packedMask (wordAt s 0) (wordAt s 1) (wordAt s 2) := by
  have h0 := allowed 0 (by decide)
  have h1 := allowed 1 (by decide)
  have h2 := allowed 2 (by decide)
  change s.mem.canRead (s.regs.regs 0#5) 8 = true at h0
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at h1
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at h2
  change ValidWidth (s.mem.read64 (s.regs.regs 1#5)) at valid
  rcases valid with h | h | h | h <;>
    simp [coreRun, ops, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, h0, h1, h2, State.writeReg,
      State.writeReg64, State.advancePC, State.readReg64, State.readReg, RegFile.read, RegFile.write,
      ptr, wordAt, execBitfield, execDataProc2, evalLogical, evalAddSub, shiftVal, shift64, packedMask,
      left3, left8, right3, decrement,
      h] <;>
    generalize s.mem.read64 (s.regs.regs 0#5) = state at * <;>
    generalize s.mem.read64 (s.regs.regs 2#5) = mask at * <;>
    exact BitVec.and_comm _ _

private theorem executeFixed : Contract := by
  intro base s e
  have allowed : Readable s := by
    intro r h
    have alternatives : r = 0 ∨ r = 1 ∨ r = 2 := by bv_omega
    rcases alternatives with h | h | h <;> subst r
    · exact e.stateReadable
    · exact e.widthReadable
    · exact e.maskReadable
  obtain ⟨front, pc, mem, live, regs, env⟩ :=
    replayCore base s 0 14 (by decide) e.image e.running (by simpa [addr] using e.pc) allowed
  let middle := coreRun base s 0 14
  have statePtr : ptr middle 0 = ptr s 0 := regs 0 (by decide)
  have link : ptr middle 30 = ptr s 30 := regs 30 (by decide)
  have result := bodyValue base s allowed e.widthValid
  rw [← reference_eq_packedMask _ _ _ e.widthValid] at result
  obtain ⟨t, suffix, ip, running, status, written, saved, env'⟩ :=
    replayEnd base middle (mem ▸ e.image) live pc
      (by rw [mem, statePtr]; exact e.outputWritable)
      (by rw [statePtr]; exact e.outputCode)
  rw [statePtr] at suffix
  have traced : coreTrace base s 0 14 ++ [(addr base 56, none, some (ptr s 0, 8)),
      (addr base 60, none, none), (addr base 64, none, none)] = fixedTrace base s := by rfl
  have ambientState := env'.trans env
  have stackPreserved : (ambient t).sp = (ambient s).sp := congrArg State.sp ambientState
  exact ⟨t, traced ▸ fetchedJoin front suffix, by rw [written, mem, statePtr, result]; rfl,
    ip.trans link, stackPreserved, running, status,
    fun r h => (saved r (by bv_omega)).trans (regs r (by omega)), ambientState⟩

private theorem executePublicTrace : PublicTrace := by
  intro base s t ⟨es, et, args, _⟩
  obtain ⟨s', sr, _, sn⟩ := executeFixed base s es
  obtain ⟨t', tr, _, tn⟩ := executeFixed base t et
  have traceEq : fixedTrace base s = fixedTrace base t := by
    unfold fixedTrace
    apply List.map_congr_left
    intro i _
    have a0 := args 0
    have a1 := args 1
    have a2 := args 2
    change ptr s 0#5 = ptr t 0#5 at a0
    change ptr s 1#5 = ptr t 1#5 at a1
    change ptr s 2#5 = ptr t 2#5 at a2
    simp [a0, a1, a2]
  exact ⟨s', t', fixedTrace base s, sr, traceEq.symm ▸ tr, sn, tn⟩

theorem equal : Expected := ⟨executeFixed, executePublicTrace⟩

end Quic.MaskHeader.ARM64

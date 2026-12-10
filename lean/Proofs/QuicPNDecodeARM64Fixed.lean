import Requirements.QuicPNDecodeARM64Fixed
import Proofs.QuicPNDecodeReference

namespace Quic.PNDecode.ARM64Fixed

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

private def registerOnly : Instr → Bool
  | .addSubImm .W64 _ (.gpr _) (.gpr _) _ _
  | .addSubImm .W64 .SUBS .xzr (.gpr _) _ _
  | .logicalImm .W64 .ANDS .xzr (.gpr _) _
  | .moveWide .W64 .MOVZ (.gpr _) _ _
  | .bitfield .W64 .UBFM (.gpr _) (.gpr _) _ _
  | .logicalShift .W64 .ORR (.gpr _) (.gpr _) (.gpr _) .LSL 0
  | .addSubShift .W64 _ (.gpr _) (.gpr _) (.gpr _) .LSL 0
  | .addSubShift .W64 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0
  | .condSelect .W64 _ (.gpr _) _ _ _
  | .dataProc2 .W64 .LSLV (.gpr _) (.gpr _) (.gpr _)
  | .dataProc2 .W64 .LSRV (.gpr _) (.gpr _) (.gpr _) => true
  | _ => false

private def scheduleAt (i : Fin words.length) : Bool :=
  match i.val with
  | 0 => decide (instruction i = .ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0))
  | 1 => decide (instruction i = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0))
  | 2 => decide (instruction i = .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0))
  | 42 => decide (instruction i = .str .X64 (.gpr 7) (.Offset (.gpr 3) 0))
  | 43 => decide (instruction i = .ret (.gpr 30))
  | _ => registerOnly (instruction i)

/-- The exact linked image consists of the three fixed loads, a register-only
body, the single fixed store and the link-register return. -/
theorem instructionSchedule (i : Fin words.length) : scheduleAt i = true := by
  decide +revert +kernel

private def CoreFrame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 4 ∧ ptr t 3 = ptr s 3 ∧
  ptr t 30 = ptr s 30 ∧ (∀ r : BitVec 5, 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

set_option linter.unusedSimpArgs false

local macro "solve_core_frame" : tactic => `(tactic|
  (simp [CoreFrame, observe, Program.evalInst, execInstWithSvc, State.advancePC,
    State.writeReg, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ptr,
    State.setPState, evalLogical, evalAddSub, ambient]
   <;> intro r hr
   <;> (first | (intro h; bv_omega) | (split <;> (first | rfl | bv_omega)))))

private theorem coreFrame (base : Word64) (s : State) (i : Fin words.length)
    (lower : 3 ≤ i.val) (upper : i.val < 42) :
    CoreFrame s ((program base).evalInst (instruction i) s) ∧
      observe s (instruction i) = (s.pc, none, none) := by
  obtain ⟨n, hn⟩ := i
  change 3 ≤ n at lower
  change n < 42 at upper
  have sites : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 := by omega
  rcases sites with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst n
  · have op : instruction ⟨3, by decide⟩ = (.addSubImm .W64 .SUB (.gpr 4) (.gpr 1) 0x008#12 false) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨4, by decide⟩ = (.logicalImm .W64 .ANDS .xzr (.gpr 4) 0xffffffffffffffe7#64) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨5, by decide⟩ = (.condSelect .W64 .CSINC (.gpr 10) .xzr .xzr .EQ) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨6, by decide⟩ = (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 0x001#12 false) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨7, by decide⟩ = (.moveWide .W64 .MOVZ (.gpr 9) 0x4000#16 48) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨8, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 9) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨9, by decide⟩ = (.condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .LS) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨10, by decide⟩ = (.logicalShift .W64 .ORR (.gpr 10) (.gpr 10) (.gpr 11) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨11, by decide⟩ = (.moveWide .W64 .MOVZ (.gpr 4) 0x0001#16 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨12, by decide⟩ = (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 1)) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨13, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 4) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨14, by decide⟩ = (.condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .CC) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨15, by decide⟩ = (.bitfield .W64 .UBFM (.gpr 5) (.gpr 4) 1 63) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨16, by decide⟩ = (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 2) (.gpr 1)) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨17, by decide⟩ = (.dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 1)) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨18, by decide⟩ = (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 0) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨19, by decide⟩ = (.addSubShift .W64 .SUBS (.gpr 6) (.gpr 7) (.gpr 4) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨20, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 6) (.gpr 6) (.gpr 7) .CS) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨21, by decide⟩ = (.addSubShift .W64 .ADD (.gpr 8) (.gpr 2) (.gpr 5) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨22, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨23, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 6) (.gpr 6) (.gpr 7) .HI) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨24, by decide⟩ = (.addSubShift .W64 .ADD (.gpr 12) (.gpr 7) (.gpr 4) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨25, by decide⟩ = (.addSubShift .W64 .SUB (.gpr 8) (.gpr 9) (.gpr 4) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨26, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨27, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 12) (.gpr 12) (.gpr 6) .CC) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨28, by decide⟩ = (.addSubShift .W64 .ADD (.gpr 8) (.gpr 7) (.gpr 5) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨29, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨30, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 7) (.gpr 12) (.gpr 6) .LS) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨31, by decide⟩ = (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 9) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨32, by decide⟩ = (.condSelect .W64 .CSINC (.gpr 12) .xzr .xzr .CC) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨33, by decide⟩ = (.logicalShift .W64 .ORR (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨34, by decide⟩ = (.moveWide .W64 .MOVZ (.gpr 8) 0x0003#16 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨35, by decide⟩ = (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0x000#12 false) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨36, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 0) (.gpr 8) .xzr .NE) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨37, by decide⟩ = (.moveWide .W64 .MOVZ (.gpr 8) 0x0002#16 0) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨38, by decide⟩ = (.addSubImm .W64 .SUBS .xzr (.gpr 10) 0x000#12 false) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨39, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 0) (.gpr 8) (.gpr 0) .NE) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨40, by decide⟩ = (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0x000#12 false) := by decide +kernel
    rw [op]
    solve_core_frame
  · have op : instruction ⟨41, by decide⟩ = (.condSelect .W64 .CSEL (.gpr 7) (.gpr 7) .xzr .EQ) := by decide +kernel
    rw [op]
    solve_core_frame


private def coreTrace (base : Word64) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => (addr base (4 * i), none, none) :: coreTrace base (i + 1) n

private def coreInstructions (i : Nat) : (n : Nat) → i + n ≤ 42 → List Instr
  | 0, _ => []
  | n + 1, bound =>
    instruction ⟨i, by change i < 44; omega⟩ :: coreInstructions (i + 1) n (by omega)

private def runCore (base : Word64) (s : State) (i n : Nat) (bound : i + n ≤ 42) : State :=
  (coreInstructions i n bound).foldl (fun t op => (program base).evalInst op t) s

private theorem replayCore (base : Word64) (n : Nat) (i : Nat) (s : State)
    (lb : 3 ≤ i) (ub : i + n ≤ 42) (image : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = addr base (4 * i)) :
    ∃ t, Fetched (program base) s (coreTrace base i n) t ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.pc = addr base (4 * (i + n)) ∧
      ptr t 3 = ptr s 3 ∧ ptr t 30 = ptr s 30 ∧
      (∀ r : BitVec 5, 13 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
      ambient t = ambient s ∧ t = runCore base s i n ub := by
  induction n generalizing i s with
  | zero => exact ⟨s, .done s, rfl, running, by simpa using pc, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  | succ n ih =>
    let index : Fin words.length := ⟨i, by change i < 44; omega⟩
    let next := (program base).evalInst (instruction index) s
    obtain ⟨⟨mem, active, npc, output, link, regs, amb⟩, observed⟩ :=
      coreFrame base s index lb (by change i < 42; omega)
    have nextPC : next.pc = addr base (4 * (i + 1)) := by
      change next.pc = _
      rw [npc, pc]
      simp [addr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨t, run, memory, status, finish, out, lr, regs', amb', calculated⟩ :=
      ih (i + 1) next (by omega) (by omega) (mem ▸ image) (active.trans running) nextPC
    have fetch : (program base).fetchMem s.mem s.pc = some (instruction index) := by
      rw [pc]
      exact fetchInstruction image index
    refine ⟨t, ?_, memory.trans mem, status, ?_, out.trans output, lr.trans link,
      fun r preserved => (regs' r preserved).trans (regs r preserved), amb'.trans amb, ?_⟩
    · have executed := Fetched.next running fetch run
      simpa only [coreTrace, observed, pc] using executed
    · rw [finish]
      congr 2 <;> omega
    · exact calculated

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
    have h : i.val < 44 := i.isLt
    exact apart (4 * i.val + j) k (by change _ < 176; omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private def load (s : State) (r : BitVec 5) : State :=
  (s.writeReg64 (.gpr r) (wordAt s r)).advancePC

private theorem replayLoad (base : Word64) (s : State) (n : Nat) (lt : n < 3)
    (image : HasImage base s.mem) (run : s.status = .Running)
    (pc : s.pc = addr base (4 * n))
    (allowed : s.mem.canRead (ptr s (BitVec.ofNat 5 n)) 8 = true) :
    Fetched (program base) s [(addr base (4 * n), some (ptr s (BitVec.ofNat 5 n), 8), none)]
      (load s (BitVec.ofNat 5 n)) := by
  let i : Fin words.length := ⟨n, by change n < 44; omega⟩
  let r := BitVec.ofNat 5 n
  have h : instruction i = .ldr .W64 .X64 false (.gpr r) (.Offset (.gpr r) 0) := by
    have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn with h | h | h <;> subst n <;> dsimp only [i, r] <;> decide +revert +kernel
  have fetch := fetchInstruction image i
  rw [h, ← pc] at fetch
  have execute : (program base).evalInst (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr r) 0)) s = load s r := by
    change s.mem.canRead (s.readReg64 (.gpr r)) 8 = true at allowed
    simp [load, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, ptr, wordAt]
  have obs : observe s (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr r) 0)) =
      (addr base (4 * n), some (ptr s r, 8), none) := by simp [observe, ptr, pc]
  have finished := Fetched.done (prog := program base) (load s r)
  rw [← execute] at finished
  have stepped := Fetched.next run fetch finished
  rw [obs, execute] at stepped
  exact stepped

private theorem fetchedJoin {prog : Program} {s t u : State} {a b : List Event}
    (h : Fetched prog s a t) (h' : Fetched prog t b u) : Fetched prog s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next run fetch _ ih => exact .next run fetch (ih h')

private theorem replayEnd (base : Word64) (s : State) (image : HasImage base s.mem)
    (run : s.status = .Running) (pc : s.pc = addr base 168)
    (allowed : s.mem.canWrite (ptr s 3) 8 = true)
    (apart : separate base (4 * words.length) (ptr s 3) 8) :
    ∃ t, Fetched (program base) s [(addr base 168, none, some (ptr s 3, 8)),
      (addr base 172, none, none)] t ∧ t.pc = ptr s 30 ∧ t.status = .Running ∧
      t.mem = s.mem.write64 (ptr s 3) (ptr s 7) ∧ t.regs = s.regs ∧ ambient t = ambient s := by
  let stored := (s.setMem (s.mem.write64 (ptr s 3) (ptr s 7))).advancePC
  let returned := stored.setPC (ptr s 30)
  have execute : (program base).evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 3) 0)) s = stored := by
    change s.mem.canWrite (s.readReg64 (.gpr 3)) 8 = true at allowed
    have permitted : s.mem.canWrite (s.readReg64 (.gpr 3#5)) 8 = true := allowed
    simp [stored, permitted, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed, ptr]
  have fetch := fetchInstruction image ⟨42, by decide⟩
  change (program base).fetchMem s.mem (addr base 168) =
    some (.str .X64 (.gpr 7) (.Offset (.gpr 3) 0)) at fetch
  rw [← pc] at fetch
  have returnedFetch := fetchInstruction (stableImage base (ptr s 3) s.mem (ptr s 7) image apart) ⟨43, by decide⟩
  have nextPC : stored.pc = addr base 172 := by
    simp [stored, State.setMem, State.advancePC, pc, addr, BitVec.add_assoc]
  change (program base).fetchMem stored.mem (addr base 172) = some (.ret (.gpr 30)) at returnedFetch
  rw [← nextPC] at returnedFetch
  have firstObs : observe s (.str .X64 (.gpr 7) (.Offset (.gpr 3) 0)) =
      (addr base 168, none, some (ptr s 3, 8)) := by simp [observe, ptr, pc]
  have secondObs : observe stored (.ret (.gpr 30)) = (addr base 172, none, none) := by
    simp [observe, nextPC]
  have last : Fetched (program base) stored [(addr base 172, none, none)] returned := by
    simpa only [secondObs] using
      (Fetched.next (show stored.status = .Running from run) returnedFetch
        (Fetched.done ((program base).evalInst (.ret (.gpr 30)) stored)))
  refine ⟨returned, ?_, rfl, run, rfl, rfl, rfl⟩
  rw [← firstObs]
  rw [← execute] at last
  exact Fetched.next run fetch last

private theorem subResult (x y : Word64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)


private def compareFlags (a b : Word64) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem compareCarry (a b : Word64) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem compareZero (a b : Word64) : (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]


private theorem addResult (x y : Word64) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]


private theorem shiftOne (old x : Word64) : evalBitfield .W64 .UBFM old x 1 63 = x >>> (1 : Nat) := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [evalBitfield, eq]

private theorem cc (a b : Word64) : (AddWithCarry64 a (~~~b) true).2.c = decide (b ≤ a) := by
  rw [← show compareFlags a b = (AddWithCarry64 a (~~~b) true).2 from rfl, compareCarry]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.le_def]

private theorem cz (a b : Word64) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  rw [← show compareFlags a b = (AddWithCarry64 a (~~~b) true).2 from rfl, compareZero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_inj]

private theorem subWidth (w : Word64) :
    (AddWithCarry64 w 18446744073709551607#64 true).1 = w - 8 := subResult w 8

private theorem cLimit (x : Word64) :
    (AddWithCarry64 x 13835058055282163711#64 true).2.c = decide (4611686018427387904#64 ≤ x) := cc x 4611686018427387904

private theorem zLimit (x : Word64) :
    (AddWithCarry64 x 13835058055282163711#64 true).2.z = (x == 4611686018427387904#64) := cz x 4611686018427387904

private theorem zZero (x : Word64) :
    (AddWithCarry64 x 18446744073709551615#64 true).2.z = (x == 0#64) := cz x 0

private theorem hiCondition (x y : Word64) : (y ≤ x ∧ x ≠ y) ↔ y < x := by bv_omega
private theorem lsCondition (x y : Word64) : (x < y ∨ x = y) ↔ x ≤ y := by bv_omega
private theorem impliesDisjunction (p q : Prop) : (p → q) ↔ ¬p ∨ q := by
  classical
  by_cases h : p <;> simp [h]

private theorem lsConditionNot (x y : Word64) : (¬ y ≤ x ∨ x = y) ↔ x ≤ y := by bv_omega
private theorem hiConditionNot (x y : Word64) : (¬ x < y ∧ x ≠ y) ↔ y < x := by bv_omega
private theorem selectLt (x y a b : Word64) :
    (if y ≤ x then a else b) = (if x < y then b else a) := by
  by_cases h : x < y
  · have h' : ¬y ≤ x := BitVec.not_le.mpr h
    simp only [if_pos h, if_neg h']
  · have h' : y ≤ x := BitVec.not_lt.mp h
    simp only [if_neg h, if_pos h']

private def setupOps : List Instr :=
  [(.addSubImm .W64 .SUB (.gpr 4) (.gpr 1) 0x008#12 false),
   (.logicalImm .W64 .ANDS .xzr (.gpr 4) 0xffffffffffffffe7#64),
   (.condSelect .W64 .CSINC (.gpr 10) .xzr .xzr .EQ),
   (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 0x001#12 false),
   (.moveWide .W64 .MOVZ (.gpr 9) 0x4000#16 48),
   (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 9) .LSL 0),
   (.condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .LS),
   (.logicalShift .W64 .ORR (.gpr 10) (.gpr 10) (.gpr 11) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 4) 0x0001#16 0),
   (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 4) .LSL 0),
   (.condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .CC),
   (.bitfield .W64 .UBFM (.gpr 5) (.gpr 4) 1 63),
   (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 2) (.gpr 1)),
   (.dataProc2 .W64 .LSLV (.gpr 7) (.gpr 7) (.gpr 1)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 0) .LSL 0)]

private def setup (base : Word64) (s : State) : State :=
  setupOps.foldl (fun t i => (program base).evalInst i t) s

private def adjustOps : List Instr :=
  [(.addSubShift .W64 .SUBS (.gpr 6) (.gpr 7) (.gpr 4) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 6) (.gpr 6) (.gpr 7) .CS),
   (.addSubShift .W64 .ADD (.gpr 8) (.gpr 2) (.gpr 5) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 6) (.gpr 6) (.gpr 7) .HI),
   (.addSubShift .W64 .ADD (.gpr 12) (.gpr 7) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 8) (.gpr 9) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 8) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 12) (.gpr 12) (.gpr 6) .CC),
   (.addSubShift .W64 .ADD (.gpr 8) (.gpr 7) (.gpr 5) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 7) (.gpr 12) (.gpr 6) .LS)]

private def adjust (base : Word64) (s : State) : State :=
  adjustOps.foldl (fun t i => (program base).evalInst i t) s

private def finalizeOps : List Instr :=
  [(.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 9) .LSL 0),
   (.condSelect .W64 .CSINC (.gpr 12) .xzr .xzr .CC),
   (.logicalShift .W64 .ORR (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 8) 0x0003#16 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0x000#12 false),
   (.condSelect .W64 .CSEL (.gpr 0) (.gpr 8) .xzr .NE),
   (.moveWide .W64 .MOVZ (.gpr 8) 0x0002#16 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 0x000#12 false),
   (.condSelect .W64 .CSEL (.gpr 0) (.gpr 8) (.gpr 0) .NE),
   (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0x000#12 false),
   (.condSelect .W64 .CSEL (.gpr 7) (.gpr 7) .xzr .EQ)]

private def finalize (base : Word64) (s : State) : State :=
  finalizeOps.foldl (fun t i => (program base).evalInst i t) s

private theorem bodyOpsExact :
    setupOps ++ adjustOps ++ finalizeOps = coreInstructions 3 39 (by decide) := by decide +kernel

private def body (base : Word64) (s : State) : State := finalize base (adjust base (setup base s))

private theorem setupValues (base : Word64) (s : State) :
    let width := ptr s 1
    let expected := ptr s 2 + 1
    let shift := width.toNat % 64
    let window : Word64 := 1#64 <<< shift
    let initial := (expected >>> shift <<< shift) + ptr s 0
    let t := setup base s
    ptr t 2 = expected ∧ ptr t 4 = window ∧ ptr t 5 = window >>> (1 : Nat) ∧
    ptr t 7 = initial ∧ ptr t 9 = 1#64 <<< (62 : Nat) ∧
    ptr t 10 = (if (width - 8) &&& ~~~24 ≠ 0 ∨ 1#64 <<< (62 : Nat) < expected then 1 else 0) ∧
    ptr t 11 = (if window ≤ ptr s 0 then 1 else 0) := by
  simp [setup, setupOps, ptr, Program.evalInst, execInstWithSvc, State.advancePC,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    evalLogical, evalAddSub, State.setPState, shiftVal, shift64, execDataProc2, execBitfield,
    shiftOne, addResult, subResult, subWidth, cc, cz, cLimit, zLimit, zZero, ConditionHolds,
    hiCondition, lsCondition, lsConditionNot, hiConditionNot, selectLt, BitVec.not_le]
  split <;> split <;> rename_i h k <;> simp_all

private theorem adjustValues (base : Word64) (s : State) :
    let initial := ptr s 7
    let lower := if ptr s 4 ≤ initial then initial - ptr s 4 else initial
    let lower := if ptr s 2 + ptr s 5 < initial then lower else initial
    let upper := if initial < ptr s 9 - ptr s 4 then initial + ptr s 4 else lower
    let t := adjust base s
    ptr t 7 = (if initial + ptr s 5 ≤ ptr s 2 then upper else lower) ∧
    ptr t 9 = ptr s 9 ∧ ptr t 10 = ptr s 10 ∧ ptr t 11 = ptr s 11 := by
  simp [adjust, adjustOps, ptr, Program.evalInst, execInstWithSvc, State.advancePC,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    evalLogical, evalAddSub, State.setPState, shiftVal, shift64, execDataProc2, execBitfield,
    shiftOne, addResult, subResult, subWidth, cc, cz, cLimit, zLimit, zZero, ConditionHolds,
    hiCondition, lsCondition, lsConditionNot, hiConditionNot, selectLt, BitVec.not_le]

private theorem finishValues (base : Word64) (s : State) (tr arg : Prop)
    [Decidable tr] [Decidable arg]
    (packetFlag : ptr s 11 = (if tr then 1 else 0))
    (argFlag : ptr s 10 = (if arg then 1 else 0)) :
    let packet := if tr ∨ ptr s 9 ≤ ptr s 7 then 3 else 0
    let status := if arg then 2 else packet
    (ptr (finalize base s) 0, ptr (finalize base s) 7) =
      (status, if status = 0 then ptr s 7 else 0) := by
  simp [finalize, finalizeOps, ptr, Program.evalInst, execInstWithSvc, State.advancePC,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    evalLogical, evalAddSub, State.setPState, shiftVal, shift64, execDataProc2, execBitfield,
    shiftOne, addResult, subResult, subWidth, cc, cz, cLimit, zLimit, zZero, ConditionHolds,
    hiCondition, lsCondition, lsConditionNot, hiConditionNot, selectLt, BitVec.not_le]
  have trWord : s.regs.regs 11#5 = (if tr then 1 else 0) := packetFlag
  have argWord : s.regs.regs 10#5 = (if arg then 1 else 0) := argFlag
  rw [trWord, argWord]
  by_cases p : tr <;> by_cases a : arg <;> simp [p, a, ← BitVec.not_le]

private theorem symbolic (base : Word64) (s : State) :
    (ptr (body base s) 0, ptr (body base s) 7) = selectedWords (ptr s 0) (ptr s 1) (ptr s 2) := by
  obtain ⟨expected, win, half, initial, lim, badArg, badTrunc⟩ := setupValues base s
  obtain ⟨candidate, lim', badArg', badTrunc'⟩ := adjustValues base (setup base s)
  rw [lim] at lim'
  rw [badArg] at badArg'
  rw [badTrunc] at badTrunc'
  rw [expected, win, half, initial, lim] at candidate
  unfold body
  rw [finishValues _ _ _ _ badTrunc' badArg', lim', candidate]
  rfl

/-- Execution has the exact architectural trace for every valid entry. The
loaded three words may be arbitrary. -/
private theorem executeFixed (base : Word64) (s : State) (e : Entry base s) :
    ∃ t, Fetched (program base) s (fixedTrace base s) t ∧ t.mem = outputMemory s ∧
      NormalReturn s t := by
  let a := load s 0
  let b := load a 1
  let c := load b 2
  have apc : a.pc = addr base 4 := by
    simp [a, load, State.advancePC, State.writeReg64, e.pc, addr]
  have bpc : b.pc = addr base 8 := by
    simp [b, load, State.advancePC, State.writeReg64, apc, addr, BitVec.add_assoc]
  have cpc : c.pc = addr base 12 := by
    simp [c, load, State.advancePC, State.writeReg64, bpc, addr, BitVec.add_assoc]
  have h0 := replayLoad base s 0 (by decide) e.image e.running
    (by simpa [addr] using e.pc) e.truncReadable
  have h1 := replayLoad base a 1 (by decide) e.image e.running apc e.bitsReadable
  have h2 := replayLoad base b 2 (by decide) e.image e.running bpc e.largestReadable
  obtain ⟨v, core, mem, run, pc, out, lr, regs, amb, calculated⟩ := replayCore base 39 3 c (by decide) (by decide)
    e.image e.running cpc
  have writable : v.mem.canWrite (ptr v 3) 8 = true := by
    rw [mem, out]
    exact e.outputWritable
  have apart : separate base (4 * words.length) (ptr v 3) 8 := by
    rw [out]
    exact e.outputCode
  obtain ⟨t, tail, retPC, retRun, tmem, tregs, tamb⟩ := replayEnd base v (mem ▸ e.image) run pc writable apart
  rw [out] at tail
  have computed : (ptr v 0, ptr v 7) = resultWords (reference s) := by
    rw [calculated]
    unfold runCore
    rw [← bodyOpsExact]
    simp only [List.foldl_append]
    change (ptr (body base c) 0, ptr (body base c) 7) = _
    rw [symbolic, selectedWords_correct]
    rfl
  have ok : ptr v 0 = (reference s).status := congrArg Prod.fst computed
  have value := congrArg Prod.snd computed
  have tpc : t.pc = ptr s 30 := retPC.trans lr
  have unchanged : ambient t = ambient s := tamb.trans amb
  have nonvol (r : BitVec 5) (preserved : 13 ≤ r.toNat) :
      t.regs.read r = s.regs.read r := by
    rw [tregs, regs r preserved]
    have n0 : r ≠ 0#5 := by bv_omega
    have n1 : r ≠ 1#5 := by bv_omega
    have n2 : r ≠ 2#5 := by bv_omega
    simp [c, b, a, load, State.advancePC, State.writeReg64, RegFile.write, RegFile.read, if_neg n0, if_neg n1, if_neg n2]
  have outmem : t.mem = outputMemory s := by
    rw [tmem, mem, out]
    change s.mem.write64 (ptr s 3) (ptr v 7) = _
    unfold outputMemory
    cases h : reference s <;> simp [h, resultWords] at value ⊢ <;> rw [value]
  have sp : (ambient t).sp = (ambient s).sp := congrArg State.sp unchanged
  refine ⟨t, ?_, outmem, tpc, sp, retRun, ?_, nonvol, unchanged⟩
  · exact fetchedJoin h0 (fetchedJoin h1 (fetchedJoin h2 (fetchedJoin core tail)))
  · simpa [ptr, State.readReg64, tregs] using ok

private theorem completePublicTrace : PublicTrace := by
  intro base s t inputs
  obtain ⟨es, et, pointers, _⟩ := inputs
  obtain ⟨s', left, _, leftRun⟩ := executeFixed base s es
  obtain ⟨t', right, _, rightRun⟩ := executeFixed base t et
  have shared : fixedTrace base s = fixedTrace base t := by
    unfold fixedTrace
    apply List.map_congr_left
    intro n hn
    have output : ptr s 3 = ptr t 3 := pointers ⟨3, by decide⟩
    rw [output]
    have reads : (if n < 3 then some (ptr s (BitVec.ofNat 5 n), 8) else none) =
        (if n < 3 then some (ptr t (BitVec.ofNat 5 n), 8) else none) := by
      split
      · rename_i h
        have p := pointers ⟨n, by omega⟩
        exact congrArg (fun a => some (a, 8)) p
      · rfl
    rw [reads]
  exact ⟨s', t', fixedTrace base s, left, shared.symm ▸ right, leftRun, rightRun⟩


theorem equal : Contract ∧ PublicTrace := ⟨executeFixed, completePublicTrace⟩

end Quic.PNDecode.ARM64Fixed

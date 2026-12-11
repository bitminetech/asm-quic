import Proofs.QuicStreamFindARM64Steps

namespace Quic.StreamFind.ARM64

open Arm64
open Quic.Rd8.ARM64 (Fetched observe stableCell stableAll)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin 16,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ m.canExec address 4 = true ∧
      m.read32 address = words[i.val]'(show i.val < words.length from i.isLt)

def reads (events : List Quic.Rd8.TraceEvent) : List (Word × Nat) :=
  events.flatMap fun e => e.2.1.toList

def writes (events : List Quic.Rd8.TraceEvent) : List (Word × Nat) :=
  events.flatMap fun e => e.2.2.toList

def Executed (entry : Word) (s : State) (offsets : List Nat) (t : State)
    (readWords writtenWords : List (Word × Nat)) : Prop :=
  ∃ events, Fetched (program entry) s events t ∧
    events.map Prod.fst = offsets.map (fun n => entry + BitVec.ofNat 64 n) ∧
    reads events = readWords ∧ writes events = writtenWords

/-- Completion stops on the first arrival at the supplied continuation. -/
def Complete (entry resume : Word) (s : State) (events : List Quic.Rd8.TraceEvent) (t : State) : Prop :=
  Fetched (program entry) s events t ∧ t.pc = resume ∧ ∀ event ∈ events, event.1 ≠ resume

theorem Complete.deterministic {entry resume : Word} {s x y : State} {xs ys : List Quic.Rd8.TraceEvent}
    (left : Complete entry resume s xs x) (right : Complete entry resume s ys y) :
    xs = ys ∧ x = y := by
  obtain ⟨leftRun, leftPC, leftOpen⟩ := left
  induction leftRun generalizing ys y with
  | done initial =>
    obtain ⟨rightRun, _, rightOpen⟩ := right
    cases rightRun with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ _ => exact (rightOpen _ List.mem_cons_self leftPC).elim
  | next _ code rest ih =>
    obtain ⟨rightRun, rightPC, rightOpen⟩ := right
    cases rightRun with
    | done => exact (leftOpen _ List.mem_cons_self rightPC).elim
    | next _ other rightRest =>
      cases Option.some.inj (code.symm.trans other)
      obtain ⟨tail, result⟩ := ih ⟨rightRest, rightPC,
        fun event member => rightOpen event (List.mem_cons_of_mem _ member)⟩
        leftPC (fun event member => leftOpen event (List.mem_cons_of_mem _ member))
      exact ⟨congrArg _ tail, result⟩

theorem one {entry : Word} {s : State} (i : Fin 16)
    (loaded : HasImage entry s.mem) (live : s.status = .Running)
    (pc : s.pc = entry + BitVec.ofNat 64 (4 * i.val)) :
    Executed entry s [4 * i.val] (executeAt entry i s)
      (observe s instructions[i.val]).2.1.toList (observe s instructions[i.val]).2.2.toList := by
  let inst := instructions[i.val]'(show i.val < instructions.length from i.isLt)
  have fetched : (program entry).fetchMem s.mem s.pc = some inst := by
    rw [pc]
    obtain ⟨aligned, executable, word⟩ := loaded i
    have decodes : decode words[i.val] = some inst := by
      have same := congrArg (fun l : List (Option Instr) => l[i.val]?) image_decodes
      dsimp only at same
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (show i.val < words.length from i.isLt),
        List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at same
      exact Option.some.inj same
    simp only [program, Program.fetchMem, aligned, executable, word, decodes, Bool.not_true]
    rfl
  refine ⟨[observe s inst], .next live fetched (.done _), ?_, ?_, ?_⟩
  · simpa [observe] using pc
  · simp [reads, inst]
  · simp [writes, inst]

theorem join {entry : Word} {s m t : State} {xs ys : List Nat} {lr rr lw rw : List (Word × Nat)}
    (a : Executed entry s xs m lr lw) (b : Executed entry m ys t rr rw) :
    Executed entry s (xs ++ ys) t (lr ++ rr) (lw ++ rw) := by
  obtain ⟨left, before, leftPCs, leftReads, leftWrites⟩ := a
  obtain ⟨right, after, rightPCs, rightReads, rightWrites⟩ := b
  have compose {s m t : State} {xs ys : List Quic.Rd8.TraceEvent}
      (x : Fetched (program entry) s xs m) (y : Fetched (program entry) m ys t) :
      Fetched (program entry) s (xs ++ ys) t := by
    induction x with
    | done _ => exact y
    | next live code _ ih => exact .next live code (ih y)
  refine ⟨left ++ right, compose before after, ?_, ?_, ?_⟩
  · simp [leftPCs, rightPCs]
  · simp [reads, ← leftReads, ← rightReads]
  · simp [writes, ← leftWrites, ← rightWrites]

theorem stableImage {base p : Word} {m : Memory} (value : Word) (loaded : HasImage base m)
    (apart : ∀ i j, i < 64 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) :
      (m.write64 p value).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll address 4 cells
  change address.toNat % 4 = 0 ∧ (m.write64 p value).canExec address 4 = true ∧
    (m.write64 p value).read32 address = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 address = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

def readyAt (entry : Word) (s : State) (off : Nat) : Prop :=
  HasImage entry s.mem ∧ s.status = .Running ∧ s.pc = entry + BitVec.ofNat 64 off

theorem sentinel_exec (entry : Word) (s : State) (start : readyAt entry s 16) :
    Executed entry s [16,20] (executeAt entry 5 (executeAt entry 4 s)) [] [] := by
  let checked := executeAt entry 4 s
  have branchPC : checked.pc = entry + 20#64 := by
    change s.pc + 4#64 = _
    rw [show s.pc = entry + 16#64 from start.2.2, BitVec.add_assoc]
    rfl
  have a := one (i := 4) start.1 start.2.1 start.2.2
  have b := one (i := 5) (show HasImage entry checked.mem from start.1)
    (show checked.status = .Running from start.2.1) branchPC
  exact join a b

theorem address_exec (entry : Word) (s : State) (start : readyAt entry s 24) :
    Executed entry s [24,28] (slot entry s) [] [] := by
  let scaled := executeAt entry 6 s
  have addPC : scaled.pc = entry + 28#64 := by
    change s.pc + 4#64 = _
    rw [show s.pc = entry + 24#64 from start.2.2, BitVec.add_assoc]
    rfl
  have a := one (i := 6) start.1 start.2.1 start.2.2
  have b := one (i := 7) (show HasImage entry scaled.mem from start.1)
    (show scaled.status = .Running from start.2.1) addPC
  exact join a b

theorem compare_exec (entry : Word) (s : State) (start : readyAt entry s 32)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 7) + 32) 8 = true) :
    Executed entry s [32,36,40] (checkID entry s)
      [(s.readReg64 (.gpr 7) + 32,8)] [] := by
  let loaded := executeAt entry 8 s
  have ldr : loaded =
      (s.writeReg64 (.gpr 8) (s.mem.read64 (s.readReg64 (.gpr 7) + 32))).advancePC :=
    Quic.Rd8.ARM64.wordLoad entry s 8 7 32 allowed
  have comparison : readyAt entry loaded 36 := by
    rw [ldr]
    refine ⟨start.1, start.2.1, ?_⟩
    change s.pc + 4#64 = entry + 36#64
    rw [show s.pc = entry + 32#64 from start.2.2, BitVec.add_assoc]
    rfl
  let compared := executeAt entry 9 loaded
  have branchPC : compared.pc = entry + 40#64 := by
    change loaded.pc + 4#64 = _
    rw [show loaded.pc = entry + 36#64 from comparison.2.2, BitVec.add_assoc]
    rfl
  have a := one (i := 8) start.1 start.2.1 start.2.2
  have b := one (i := 9) comparison.1 comparison.2.1 comparison.2.2
  have c := one (i := 10) (show HasImage entry compared.mem from comparison.1)
    (show compared.status = .Running from comparison.2.1) branchPC
  exact join a (join b c)

theorem next_exec (entry : Word) (s : State) (start : readyAt entry s 44)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 7) + 24) 8 = true) :
    Executed entry s [44,48] (executeAt entry 12 (executeAt entry 11 s))
      [(s.readReg64 (.gpr 7) + 24,8)] [] := by
  let loaded := executeAt entry 11 s
  have ldr : loaded =
      (s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 7) + 24))).advancePC :=
    Quic.Rd8.ARM64.wordLoad entry s 5 7 24 allowed
  have jump : readyAt entry loaded 48 := by
    rw [ldr]
    refine ⟨start.1, start.2.1, ?_⟩
    change s.pc + 4#64 = entry + 48#64
    rw [show s.pc = entry + 44#64 from start.2.2, BitVec.add_assoc]
    rfl
  exact join (one (i := 11) start.1 start.2.1 start.2.2) (one (i := 12) jump.1 jump.2.1 jump.2.2)

theorem entry_exec (entry : Word) (s : State) (start : readyAt entry s 0)
    (tableOK : s.mem.canRead (s.readReg64 (.gpr 0) + 928) 8 = true)
    (headOK : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true)
    (idOK : s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true) :
    Executed entry s [0,4,8,12] (loadInputs entry s)
      [(s.readReg64 (.gpr 0) + 928,8),(s.readReg64 (.gpr 1),8),(s.readReg64 (.gpr 2),8)] [] := by
  let m := (s.writeReg64 (.gpr 4) (s.mem.read64 (s.readReg64 (.gpr 0) + 928))).advancePC
  let h := (m.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 1)))).advancePC
  let q := (h.writeReg64 (.gpr 2) (s.mem.read64 (s.readReg64 (.gpr 2)))).advancePC
  have tableStep : executeAt entry 0 s = m := Quic.Rd8.ARM64.wordLoad entry s 4 0 928 tableOK
  have headStep : executeAt entry 1 m = h := by
    have allowed : m.mem.canRead (m.readReg64 (.gpr 1) + 0) 8 = true := by simpa using headOK
    simpa [h] using Quic.Rd8.ARM64.wordLoad entry m 5 1 0 allowed
  have idStep : executeAt entry 2 h = q := by
    have allowed : h.mem.canRead (h.readReg64 (.gpr 2) + 0) 8 = true := by simpa using idOK
    simpa [q] using Quic.Rd8.ARM64.wordLoad entry h 2 2 0 allowed
  have atStart : s.pc = entry := by simpa using start.2.2
  have mPC : m.pc = entry + 4#64 := by change s.pc + 4#64 = _; rw [atStart]
  have hPC : h.pc = entry + 8#64 := by change m.pc + 4#64 = _; rw [mPC, BitVec.add_assoc]; rfl
  have qPC : q.pc = entry + 12#64 := by change h.pc + 4#64 = _; rw [hPC, BitVec.add_assoc]; rfl
  have a := one (i := 0) start.1 start.2.1 start.2.2
  have b := one (i := 1) (show HasImage entry m.mem from start.1) (show m.status = .Running from start.2.1) mPC
  have c := one (i := 2) (show HasImage entry h.mem from start.1) (show h.status = .Running from start.2.1) hPC
  have d := one (i := 3) (show HasImage entry q.mem from start.1) (show q.status = .Running from start.2.1) qPC
  rw [tableStep] at a
  rw [headStep] at b
  rw [idStep] at c
  unfold loadInputs
  rw [tableStep, headStep, idStep]
  have toolTrace := join a (join b (join c d))
  have mHead : m.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) := rfl
  have hID : h.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) := rfl
  change Executed entry s [0,4,8,12] (executeAt entry 3 q)
    [(s.readReg64 (.gpr 0) + 928,8),(m.readReg64 (.gpr 1) + 0#64,8),(h.readReg64 (.gpr 2) + 0#64,8)] [] at toolTrace
  simpa only [mHead, hID, BitVec.add_zero] using toolTrace

theorem return_exec (entry : Word) (s : State) (start : readyAt entry s 52)
    (outputOK : s.mem.canWrite (s.readReg64 (.gpr 3)) 8 = true)
    (separate : ∀ i j, i < 64 → j < 8 →
      entry + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 3) + BitVec.ofNat 64 j) :
    Executed entry s [52,56,60] (returnResult entry s) [] [(s.readReg64 (.gpr 3),8)] := by
  let w := s.readReg64 (.gpr 5)
  let p := s.readReg64 (.gpr 3)
  let stored := (s.setMem (s.mem.write64 p w)).advancePC
  have write : executeAt entry 13 s = stored := by
    have allowed : s.mem.canWrite (p + 0) 8 = true := by simpa [p] using outputOK
    simpa [stored, w] using Quic.Rd8.ARM64.wordStore entry s 5 3 0 allowed
  have stable := stableImage w start.1 separate
  have storedPC : stored.pc = entry + 56#64 := by
    change s.pc + 4#64 = _
    rw [show s.pc = entry + 52#64 from start.2.2, BitVec.add_assoc]
    rfl
  let cleared := executeAt entry 14 stored
  have clearPC : cleared.pc = entry + 60#64 := by
    change stored.pc + 4#64 = _
    rw [storedPC, BitVec.add_assoc]
    rfl
  have a := one (i := 13) start.1 start.2.1 start.2.2
  have b := one (i := 14) (show HasImage entry stored.mem from stable)
    (show stored.status = .Running from start.2.1) storedPC
  have c := one (i := 15) (show HasImage entry cleared.mem from stable)
    (show cleared.status = .Running from start.2.1) clearPC
  rw [write] at a
  unfold returnResult
  rw [write]
  have trace := join a (join b c)
  change Executed entry s [52,56,60] (executeAt entry 15 (executeAt entry 14 stored)) [] [(p + 0#64,8)] at trace
  simpa only [BitVec.add_zero, p] using trace

end Quic.StreamFind.ARM64

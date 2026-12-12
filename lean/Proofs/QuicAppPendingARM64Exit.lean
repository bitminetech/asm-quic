import Arm64.Trusted.ISA.Semantics
import Models.QuicAppPendingLinked

namespace Quic.AppPending.ARM64

open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Word := BitVec 64

private def packWords : List (BitVec 8) → List (BitVec 32)
  | a :: b :: c :: d :: rest => (d ++ c ++ b ++ a) :: packWords rest
  | _ => []

def words : List (BitVec 32) := packWords (Linked.arm64.map UInt8.toBitVec)

def program (base : Word) : Program :=
  { Program.ofSvc noSyscalls with base, code := Linked.arm64.map UInt8.toBitVec }

def suffix : Bool → List Instr
  | true => [.moveWide .W64 .MOVZ (.gpr 9) 1 0,
    .str .X64 (.gpr 9) (.Offset .x3 0), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]
  | false => [.str .X64 .xzr (.Offset .x3 0), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def start : Bool → Nat
  | true => 65
  | false => 69

theorem decode_image : words.length = 72 ∧ (words.map decode).all Option.isSome = true := by
  decide +kernel

theorem decode_suffix (pending : Bool) :
    ((words.drop (start pending)).take (suffix pending).length).map decode =
      (suffix pending).map some := by
  cases pending <;> decide +kernel

private def execute (base : Word) (pending : Bool) (s : State) : State :=
  (suffix pending).foldl (fun curr i => (program base).evalInst i curr) s

theorem exit_effect (base : Word) (pending : Bool) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x3) 8 = true) :
    let t := execute base pending s
    t.status = s.status ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = 0 ∧
    (∀ i : BitVec 5, i ≥ 19 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    t.vregs = s.vregs ∧
    t.mem = s.mem.write64 (s.readReg64 .x3) (if pending then 1 else 0) := by
  cases pending <;>
    simp [execute, suffix, Program.evalInst, execInstWithSvc, execMoveWide,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      MemWidth.bytes, State.advancePC, State.setPC, State.setMem, State.writeReg,
      State.writeReg64, State.readReg64, State.readReg, Reg.x0, Reg.x3, Reg.lr,
      Memory.writeSized, RegFile.read, RegFile.write] at writable ⊢
  all_goals
    simp [writable]
    intro i ge
    have nonzero : i ≠ 0#5 := by bv_omega
    have not9 : i ≠ 9#5 := by bv_omega
    rw [if_neg nonzero]
    try rw [if_neg not9]

private theorem samePerm8 (m : Memory) (p a : Word) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

private theorem samePerm64 (m : Memory) (p a x : Word) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, samePerm8]

private theorem sameCanExec (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canExec a n = m.canExec a n := by
  unfold Memory.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, samePerm64, ih]

private theorem sameRead32 (m : Memory) (p a x : Word)
    (apart : ∀ i j, i < 4 → j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p x).read32 a = m.read32 a := by
  have each (i : Nat) (hi : i < 4) :
      (m.write64 p x).cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i) := by
    have zero : a + BitVec.ofNat 64 i ≠ p := by simpa using apart i 0 hi (by decide)
    simp [Memory.write64, Memory.write8, zero, apart i 1 hi (by decide),
      apart i 2 hi (by decide), apart i 3 hi (by decide), apart i 4 hi (by decide),
      apart i 5 hi (by decide), apart i 6 hi (by decide), apart i 7 hi (by decide)]
  simp only [Memory.read32, Memory.read8, BitVec.add_zero]
  rw [show (m.write64 p x).cells a = m.cells a by simpa using each 0 (by decide)]
  rw [show (m.write64 p x).cells (a + 1#64) = m.cells (a + 1#64) from each 1 (by decide),
      show (m.write64 p x).cells (a + 2#64) = m.cells (a + 2#64) from each 2 (by decide),
      show (m.write64 p x).cells (a + 3#64) = m.cells (a + 3#64) from each 3 (by decide)]


def exitBase (base : Word) (pending : Bool) : Word :=
  base + BitVec.ofNat 64 (4 * start pending)

structure ExitLoaded (base : Word) (pending : Bool) (s : State) : Prop where
  running : s.status = .Running
  entry : s.pc = exitBase base pending
  writable : s.mem.canWrite (s.readReg64 .x3) 8 = true
  image : ∀ i : Fin (suffix pending).length,
    let pc := exitBase base pending + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[start pending + i.val]!
  separate : ∀ i j, i < 4 * (suffix pending).length → j < 8 →
    exitBase base pending + BitVec.ofNat 64 i ≠ s.readReg64 .x3 + BitVec.ofNat 64 j

inductive ExactSteps (p : Program) : Nat → State → State → Prop where
  | done (s : State) : ExactSteps p 0 s s
  | next {n s t u} : Step p s t → ExactSteps p n t u → ExactSteps p (n + 1) s u

private theorem at_decode (pending : Bool) (i : Fin (suffix pending).length) :
    decode words[start pending + i.val]! = some (suffix pending)[i.val]! := by
  cases pending
  · have limited : i.val < 3 := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with h | h | h <;> rw [h] <;> decide +kernel
  · have limited : i.val < 4 := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases cases with h | h | h | h <;> rw [h] <;> decide +kernel

private def outputMem (pending : Bool) (s : State) : Memory :=
  s.mem.write64 (s.readReg64 .x3) (if pending then 1 else 0)

private theorem fetch_exit {base pending s} (e : ExitLoaded base pending s)
    (i : Fin (suffix pending).length) (written : Bool) :
    (program base).fetchMem (if written then outputMem pending s else s.mem)
        (exitBase base pending + BitVec.ofNat 64 (4 * i.val)) =
      some (suffix pending)[i.val]! := by
  let pc := exitBase base pending + BitVec.ofNat 64 (4 * i.val)
  have ⟨align, executable, code⟩ := e.image i
  have readSame : (outputMem pending s).read32 pc = s.mem.read32 pc := by
    apply sameRead32
    intro a b ha hb
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.separate (4 * i.val + a) b (by have := i.isLt; omega) hb
  have execSame : (outputMem pending s).canExec pc 4 = true :=
    (sameCanExec _ _ _ _ _).trans executable
  unfold Program.fetchMem
  change (if false then none else if pc.toNat % 4 ≠ 0 then none else if !_ then none else _) = _
  change pc.toNat % 4 = 0 at align
  rw [if_neg (not_not_intro align)]
  dsimp only [pc] at readSame execSame
  cases written
  · simpa only [Bool.false_eq_true, if_false, executable, Bool.not_true, code] using at_decode pending i
  · simpa only [if_true, execSame, Bool.not_true, Bool.false_eq_true, if_false, readSame, code] using at_decode pending i

private def afterMov (s : State) : State := (s.writeReg64 (.gpr 9) 1).advancePC

private def afterStore (pending : Bool) (s : State) : State :=
  (((if pending then afterMov s else s).setMem (outputMem pending s))).advancePC

private def afterStatus (pending : Bool) (s : State) : State :=
  ((afterStore pending s).writeReg64 .x0 0).advancePC

private def afterReturn (pending : Bool) (s : State) : State :=
  (afterStatus pending s).setPC (s.readReg64 .lr)

private theorem takeStep {base : Word} {s t : State} {i : Instr}
    (running : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
    (effect : (program base).evalInst i s = t) : Step (program base) s t :=
  effect ▸ Step.exec running fetched

theorem fetched_exit (base : Word) (pending : Bool) (s : State) (e : ExitLoaded base pending s) :
    ExactSteps (program base) (suffix pending).length s (afterReturn pending s) ∧
      afterReturn pending s = execute base pending s := by
  cases pending
  · have fetch0 : (program base).fetchMem s.mem s.pc = some (suffix false)[0]! := by
      rw [e.entry]
      simpa using fetch_exit e ⟨0, by decide⟩ false
    have fetch1 : (program base).fetchMem (afterStore false s).mem (afterStore false s).pc =
        some (suffix false)[1]! := by
      simpa [afterStore, State.advancePC, State.setMem, e.entry] using fetch_exit e ⟨1, by decide⟩ true
    have fetch2 : (program base).fetchMem (afterStatus false s).mem (afterStatus false s).pc =
        some (suffix false)[2]! := by
      simpa [afterStatus, afterStore, State.advancePC, State.setMem, State.writeReg64,
        e.entry, BitVec.add_assoc] using fetch_exit e ⟨2, by decide⟩ true
    have effect0 : (program base).evalInst (suffix false)[0]! s = afterStore false s := by
      change (if !(s.mem.canWrite (s.readReg64 .x3 + 0) 8) then _ else _) = _
      have permit : s.mem.canWrite (s.readReg64 .x3 + 0) 8 = true := by simpa using e.writable
      rw [permit]
      simp [afterStore, outputMem, State.setMem, State.advancePC, State.readReg64,
        RegFile.read, Memory.writeSized]
    have effect1 : (program base).evalInst (suffix false)[1]! (afterStore false s) =
        afterStatus false s := rfl
    have effect2 : (program base).evalInst (suffix false)[2]! (afterStatus false s) =
        afterReturn false s := rfl
    refine ⟨.next (takeStep e.running fetch0 effect0) <|
      .next (takeStep e.running fetch1 effect1) <| .next (takeStep e.running fetch2 effect2) <|
      .done _, ?_⟩
    symm
    change (program base).evalInst (suffix false)[2]!
      ((program base).evalInst (suffix false)[1]! ((program base).evalInst (suffix false)[0]! s)) = _
    rw [effect0, effect1, effect2]
  · have fetch0 : (program base).fetchMem s.mem s.pc = some (suffix true)[0]! := by
      rw [e.entry]
      simpa using fetch_exit e ⟨0, by decide⟩ false
    have fetch1 : (program base).fetchMem (afterMov s).mem (afterMov s).pc = some (suffix true)[1]! := by
      simpa [afterMov, State.advancePC, State.writeReg64, e.entry] using fetch_exit e ⟨1, by decide⟩ false
    have fetch2 : (program base).fetchMem (afterStore true s).mem (afterStore true s).pc =
        some (suffix true)[2]! := by
      simpa [afterStore, afterMov, State.advancePC, State.setMem, State.writeReg64,
        e.entry, BitVec.add_assoc] using fetch_exit e ⟨2, by decide⟩ true
    have fetch3 : (program base).fetchMem (afterStatus true s).mem (afterStatus true s).pc =
        some (suffix true)[3]! := by
      simpa [afterStatus, afterStore, afterMov, State.advancePC, State.setMem, State.writeReg64,
        e.entry, BitVec.add_assoc] using fetch_exit e ⟨3, by decide⟩ true
    have effect0 : (program base).evalInst (suffix true)[0]! s = afterMov s := rfl
    have effect1 : (program base).evalInst (suffix true)[1]! (afterMov s) = afterStore true s := by
      change (if !(s.mem.canWrite (s.readReg64 .x3 + 0) 8) then _ else _) = _
      have permit : s.mem.canWrite (s.readReg64 .x3 + 0) 8 = true := by simpa using e.writable
      rw [permit]
      simp [afterStore, afterMov, outputMem, State.setMem, State.advancePC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, Memory.writeSized]
    have effect2 : (program base).evalInst (suffix true)[2]! (afterStore true s) =
        afterStatus true s := rfl
    have effect3 : (program base).evalInst (suffix true)[3]! (afterStatus true s) =
        afterReturn true s := rfl
    refine ⟨.next (takeStep e.running fetch0 effect0) <| .next (takeStep e.running fetch1 effect1) <|
      .next (takeStep e.running fetch2 effect2) <| .next (takeStep e.running fetch3 effect3) <|
      .done _, ?_⟩
    symm
    change (program base).evalInst (suffix true)[3]! ((program base).evalInst (suffix true)[2]!
      ((program base).evalInst (suffix true)[1]! ((program base).evalInst (suffix true)[0]! s))) = _
    rw [effect0, effect1, effect2, effect3]

theorem ExactSteps.append {p : Program} {a b : Nat} {s t u : State}
    (first : ExactSteps p a s t) (last : ExactSteps p b t u) : ExactSteps p (a + b) s u := by
  induction first with
  | done => simpa using last
  | next step _ ih => simpa only [Nat.succ_add] using ExactSteps.next step (ih last)

theorem fetched_exit_effect (base : Word) (pending : Bool) (s : State)
    (loaded : ExitLoaded base pending s) :
    ∃ count t, ExactSteps (program base) count s t ∧ count ≤ 4 ∧
      t.status = s.status ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 0 ∧
      (∀ i : BitVec 5, i ≥ 19 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      t.vregs = s.vregs ∧ t.mem = s.mem.write64 (s.readReg64 .x3) (if pending then 1 else 0) := by
  have ⟨ran, outcome⟩ := fetched_exit base pending s loaded
  have bound : (suffix pending).length ≤ 4 := by cases pending <;> decide
  exact ⟨_, _, ran, bound, outcome.symm ▸ exit_effect base pending s loaded.writable⟩

#print axioms fetched_exit
#print axioms decode_image
#print axioms decode_suffix
#print axioms exit_effect

end Quic.AppPending.ARM64

import Expected.QuicHpMaskARM64SetupReplay
import Proofs.QuicHpMaskARM64Setup

import Std.Tactic.BVDecide

namespace Quic.HpMask.ARM64
open Arm64

private def Linear (instr : Instr) : Prop :=
  ∀ s, (execInstWithSvc noSyscalls instr s).status = .Running →
    s.status = .Running ∧ (execInstWithSvc noSyscalls instr s).pc = s.pc + 4#64

private theorem writeRegFields (s : State) (reg : Reg) (value : Address) :
     (s.writeReg .W64 reg value).status = s.status ∧
       (s.writeReg .W64 reg value).pc = s.pc := by
  cases reg <;> exact ⟨rfl, rfl⟩

private theorem stpOffset (x y reg : Reg) (offset : Address) :
    Linear (.stp .W64 x y (.Offset reg offset)) := by
  intro s running
  simp only [execInstWithSvc, execStp] at running ⊢
  split at running <;> simp_all [State.setStatus]
  split at running <;> simp_all [State.advancePC, evalAddrMode, State.setMem]

private theorem ldrOffset (x reg : Reg) (offset : Address) :
    Linear (.ldr .W64 .X64 false x (.Offset reg offset)) := by
  intro s running
  simp only [execInstWithSvc, execLdr] at running ⊢
  split at running <;> simp_all [State.setStatus]
  split at running <;> simp_all [State.advancePC, evalAddrMode, (writeRegFields _ _ _).1,
    (writeRegFields _ _ _).2]

private theorem strOffset (x reg : Reg) (offset : Address) :
    Linear (.str .X64 x (.Offset reg offset)) := by
  intro s running
  simp only [execInstWithSvc, execStr] at running ⊢
  split at running <;> simp_all [State.setStatus]
  split at running <;> simp_all [State.advancePC, evalAddrMode, State.setMem]

private theorem setupLinear (instr : Instr) (inside : instr ∈ setupInstructions.drop 1) : Linear instr := by
  simp only [setupInstructions, List.drop, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst instr
  · intro s running; exact ⟨running, rfl⟩
  · exact stpOffset _ _ _ _
  · exact stpOffset _ _ _ _
  · exact stpOffset _ _ _ _
  · exact stpOffset _ _ _ _
  · exact stpOffset _ _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩
  · exact ldrOffset _ _ _
  · exact ldrOffset _ _ _
  · exact stpOffset _ _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · exact strOffset _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩
  · exact strOffset _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · exact strOffset _ _ _
  · exact stpOffset _ _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · exact strOffset _ _ _
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩
  · intro s running; exact ⟨running, rfl⟩

private theorem staged_next (s : State) (i : Nat) (h : i < 27) :
    stagedPrefix s (i + 1) =
      execInstWithSvc noSyscalls (setupInstructions[i]'(show i < setupInstructions.length from h))
        (stagedPrefix s i) := by
  have lt : i < setupInstructions.length := h
  rw [stagedPrefix, List.take_succ_eq_append_getElem lt, List.foldl_append]
  rfl

private theorem inTail (i : Nat) (lo : 1 ≤ i) (hi : i < 27) :
    setupInstructions[i]'(show i < setupInstructions.length from hi) ∈ setupInstructions.drop 1 := by
  have lt : i - 1 < (setupInstructions.drop 1).length := by
    change i - 1 < 26
    omega
  have mem := List.getElem_mem lt
  simp only [List.getElem_drop, show 1 + (i - 1) = i by omega] at mem
  exact mem

private theorem running_at (s : State) (endRunning : (stagedPrefix s 27).status = .Running)
    (i remaining : Nat) (sum : i + remaining = 27) (lo : 1 ≤ i) : (stagedPrefix s i).status = .Running := by
  induction remaining generalizing i with
  | zero => simpa [show i = 27 by omega] using endRunning
  | succ remaining ih =>
    have h : i < 27 := by omega
    have next := ih (i + 1) (by omega) (by omega)
    rw [staged_next s i h] at next
    exact (setupLinear _ (inTail i lo h) _ next).1

private theorem toEndPC (s : State) (endRunning : (stagedPrefix s 27).status = .Running)
    (i remaining : Nat) (sum : i + remaining = 27) (lo : 1 ≤ i) :
    (stagedPrefix s i).pc + BitVec.ofNat 64 (4 * remaining) = (stagedPrefix s 27).pc := by
  induction remaining generalizing i with
  | zero => simp [show i = 27 by omega]
  | succ remaining ih =>
    have lt : i < 27 := by omega
    have advance := ih (i + 1) (by omega) (by omega)
    have nextRun := running_at s endRunning (i + 1) (27 - (i + 1)) (by omega) (by omega)
    rw [staged_next s i lt] at nextRun advance
    have step := (setupLinear _ (inTail i lo lt) _ nextRun).2
    rw [step] at advance
    simpa [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (4#64)] using advance

private theorem prefix_pc (s : State) (ready : SetupReady s) (endRunning : (stagedPrefix s 27).status = .Running)
    (i : Nat) (h : i ≤ 27) : (stagedPrefix s i).pc = s.pc + BitVec.ofNat 64 (4 * i) := by
  by_cases isZero : i = 0
  · simp [stagedPrefix, isZero]
  have target : (stagedPrefix s 27).pc = s.pc + 108#64 := (setup_effect s ready).2.1
  have path := toEndPC s endRunning i (27 - i) (by omega) (by omega)
  rw [target] at path
  have sum : 4 * i + 4 * (27 - i) = 108 := by omega
  have equal : (stagedPrefix s i).pc + BitVec.ofNat 64 (4 * (27 - i)) =
      (s.pc + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * (27 - i)) := by
    rw [path, BitVec.add_assoc, ← BitVec.ofNat_add, sum]
  have cancel (a b c : Address) (eq : a + c = b + c) : a = b := by bv_decide
  exact cancel _ _ _ equal

private theorem noSvc (profile : Profile) (base : Address) (instr : Instr)
    (inside : instr ∈ setupInstructions) (s : State) :
    (program profile base).evalInst instr s = execInstWithSvc noSyscalls instr s := by
  simp only [setupInstructions, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst instr <;> rfl

private theorem fetchByWord (profile : Profile) (base : Address) (m : Memory) (pc : Address)
    (aligned : pc.toNat % 4 = 0) (executable : m.canExec pc 4 = true) :
    (program profile base).fetchMem m pc = Arm64.decode (m.read32 pc) := by
  simp [program, Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?,
    aligned, executable]

private theorem append_step {p : Program} {a b c : State} (first : Steps p a b)
    (last : Step p b c) : Steps p a c := by
  induction first with
  | refl => exact Steps.step last (Steps.refl _)
  | step step _ ih => exact Steps.step step (ih last)

theorem setup_replay : SetupReplayExpected := by
  intro profile base s run ready loaded
  have finish : (stagedPrefix s 27).status = .Running :=
    (setup_effect s ready).2.2.1.trans run
  have fetched (i : Fin 27) : Step (program profile base) (stagedPrefix s i.val) (stagedPrefix s (i.val + 1)) := by
    have status : (stagedPrefix s i.val).status = .Running := by
      by_cases isZero : i.val = 0
      · simpa [isZero, stagedPrefix] using run
      · exact running_at s finish i.val (27 - i.val) (by have := i.isLt; omega) (by omega)
    have pc := prefix_pc s ready finish i.val (Nat.le_of_lt i.isLt)
    obtain ⟨aligned, executable, word⟩ := loaded i
    have correspondence :=
      congrArg (fun xs : List (Option Instr) => xs[i.val]?) (setup_decode profile)
    dsimp only at correspondence
    have bound : i.val < ((words profile).take 27).length := by cases profile <;> exact i.isLt
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem bound,
      List.getElem?_eq_getElem (show i.val < setupInstructions.length from i.isLt)] at correspondence
    have decoded := Option.some.inj correspondence
    simp only [List.getElem_take] at decoded
    have evaluation : Step (program profile base) (stagedPrefix s i.val)
        ((program profile base).evalInst setupInstructions[i.val] (stagedPrefix s i.val)) := by
      apply Step.exec (inst := setupInstructions[i.val]) status
      rw [pc, fetchByWord _ _ _ _ aligned executable, word]
      exact decoded
    rw [staged_next s i.val i.isLt]
    exact (noSvc profile base _ (List.getElem_mem _) _ ) ▸ evaluation
  have replay (i : Nat) (h : i ≤ 27) : Steps (program profile base) s (stagedPrefix s i) := by
    induction i with
    | zero => exact Steps.refl _
    | succ i ih => exact append_step (ih (by omega)) (fetched ⟨i, by omega⟩)
  exact replay 27 (by decide)

end Quic.HpMask.ARM64

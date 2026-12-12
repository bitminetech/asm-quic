import Proofs.QuicDerSigPutARM64Second

namespace Quic.DerSigPut.ARM64
open Arm64

structure Stable (s t : State) : Prop where
  regs : ∀ i : BitVec 5, 6 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → t.regs.read i = s.regs.read i
  fields : { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem, sp := s.sp } = s

theorem Stable.refl (s : State) : Stable s s := ⟨fun _ _ _ _ => rfl, rfl⟩

theorem Stable.trans {s t u : State} (first : Stable s t) (second : Stable t u) : Stable s u := by
  refine ⟨fun i hi fp lr => (second.regs i hi fp lr).trans (first.regs i hi fp lr), ?_⟩
  have f := congrArg (fun q : State =>
    {q with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem, sp := s.sp }) second.fields
  exact f.trans first.fields

theorem Stable.restore {s t : State} (stable : Stable s t) (sp : t.sp = s.sp)
    (fp : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29))
    (lr : t.readReg64 .lr = s.readReg64 .lr) : Frame s t := by
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases atFP : i = 29#5
    · subst i
      exact fp
    by_cases atLR : i = 30#5
    · subst i
      exact lr
    exact stable.regs i hi atFP atLR
  · have fields := stable.fields
    rw [← sp] at fields
    exact fields

theorem Stable.integer {s t : State} (f : Quic.DerIntPut.ARM64.Frame s t) : Stable s t := by
  refine ⟨?_, ?_⟩
  · intro i hi _ _
    apply f.1 i
    all_goals intro c; rw [c] at hi; contradiction
  · have adjusted := congrArg (fun q : State => {q with sp := s.sp}) f.2
    exact adjusted

theorem scalarStable (s : State) (i : Nat) (inRange : i < 28) : Stable s (scalar s i) := by
  have caseI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases caseI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [scalar]
  all_goals first
    | exact ⟨fun _ _ _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j bound fp lr
      have x0 : j ≠ 0#5 := by intro c; rw [c] at bound; contradiction
      have x1 : j ≠ 1#5 := by intro c; rw [c] at bound; contradiction
      have x2 : j ≠ 2#5 := by intro c; rw [c] at bound; contradiction
      have x3 : j ≠ 3#5 := by intro c; rw [c] at bound; contradiction
      simp [State.setPC, State.advancePC, State.writeReg64, RegFile.read, RegFile.write,
        x0, x1, x2, x3, fp, lr]

theorem stableSequence (s : State) (ns : List Nat) (bound : ∀ i ∈ ns, i < 28) :
    Stable s (ns.foldl scalar s) := by
  induction ns generalizing s with
  | nil => exact Stable.refl s
  | cons i tail ih =>
    exact (scalarStable s i (bound i List.mem_cons_self)).trans
      (ih (scalar s i) (fun j hj => bound j (List.mem_cons_of_mem _ hj)))

theorem prologueStable (s : State) : Stable s (prologueState s) :=
  stableSequence s [0, 1, 2, 3, 4, 5, 6] (by decide)

theorem middleStable (s : State) : Stable s (middleState s) :=
  stableSequence s [7, 8, 9, 10, 11, 12, 13, 14] (by decide)

end Quic.DerSigPut.ARM64

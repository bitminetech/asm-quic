import Proofs.QuicRxLimitsARM64Memory
import Proofs.QuicRxLimitsARM64Flags

set_option maxRecDepth 5000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace Quic.RxLimits.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load Profile)

def expectedObservation (p : Public) (i : Nat) : Access :=
  let reader := fun a => ⟨site p.entry i, 4, some (a, 8), none⟩
  let writer := fun a => ⟨site p.entry i, 4, none, some (a, 8)⟩
  match i with
  | 0 => reader p.buffers.request
  | 4 => reader (address p.buffers.request 8)
  | 5 => reader (address p.buffers.stream 328)
  | 8 => reader (address p.buffers.stream 320)
  | 16 => reader (address p.buffers.stream 336)
  | 22 => reader (address p.buffers.connection 2136)
  | 25 => reader (address p.buffers.connection 2128)
  | 28 => writer (address p.buffers.stream 320)
  | 29 => writer (address p.buffers.connection 2136)
  | 32 => writer (address p.buffers.stream 328)
  | 37 => writer p.buffers.output
  | _ => ⟨site p.entry i, 4, none, none⟩

def Plan (p : Public) : List Nat → State → State → Prop
  | [], s, t => s = t
  | i :: is, s, t =>
    s.pc = site p.entry i ∧ grant s i ∧
    (instructions[i]?.map fun inst => observation inst s) = some (expectedObservation p i) ∧
    Plan p is (scalar p.entry s i) t

def along (p : Public) (s : State) (rows : List Nat) : State :=
  rows.foldl (scalar p.entry) s

theorem preservation_trans {s t u : State} (h : preserved s t) (j : preserved t u) :
    preserved s u := by
  refine ⟨fun i h0 h4 h5 h6 h7 h8 => (j.1 i h0 h4 h5 h6 h7 h8).trans (h.1 i h0 h4 h5 h6 h7 h8), ?_⟩
  exact (congrArg (fun a : State => {a with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc}) j.2).trans h.2

theorem scalar_preserved (p : Public) (s : State) (i : Nat) (hi : i < 40) :
    preserved s (scalar p.entry s i) := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [scalar]
  all_goals try split
  all_goals refine ⟨?_, rfl⟩
  all_goals intro j h0 h4 h5 h6 h7 h8
  all_goals change j ≠ 0#5 at h0
  all_goals change j ≠ 4#5 at h4
  all_goals change j ≠ 5#5 at h5
  all_goals change j ≠ 6#5 at h6
  all_goals change j ≠ 7#5 at h7
  all_goals change j ≠ 8#5 at h8
  all_goals simp [State.setPC, State.writeReg64, State.setPState, State.setMem,
    RegFile.read, RegFile.write, h0, h4, h5, h6, h7, h8]

def scalarWritten (s : State) (i : Nat) : Word :=
  match i with
  | 28 | 32 => reg s .x4
  | _ => reg s .x7

theorem scalar_mem (p : Public) (s : State) (i : Fin words.length)
    (obs : observation (instructions[i.val]'(by exact i.isLt)) s = expectedObservation p i.val) :
    (scalar p.entry s i.val).mem = match (expectedObservation p i.val).write with
      | none => s.mem
      | some (a, _) => s.mem.write64 a (scalarWritten s i.val) := by
  obtain ⟨i, hi⟩ := i
  change i < 40 at hi
  have siteIndex : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases siteIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [scalar, expectedObservation, scalarWritten, Fin.val_mk]
  all_goals try (split <;> rfl)
  all_goals try rfl
  all_goals
    have h := congrArg Access.write obs
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, observation,
      expectedObservation, Fin.val_mk, Option.some.injEq, Prod.mk.injEq, true_and, and_true,
      evalAddrMode] at h
    exact congrArg (fun a => s.mem.write64 a _) h

theorem run_unique {base stop : Address} {s t u : State} {es fs : List Access}
    (a : Executes base stop es s t) (b : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction a generalizing fs u with
  | done s ret =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | step _ never _ _ => exact (never ret).elim
  | @step es s t inst live never fetch tail ih =>
    cases b with
    | done _ e => exact (never e).elim
    | @step fs s u j live' never' fetch' tail' =>
      have eq := Option.some.inj (fetch.symm.trans fetch')
      subst j
      obtain ⟨events, final⟩ := ih tail'
      exact ⟨congrArg (observation inst s :: ·) events, final⟩

end Quic.RxLimits.ARM64

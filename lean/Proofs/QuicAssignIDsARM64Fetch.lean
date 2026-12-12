import Expected.QuicAssignIDsARM64Baseline
import Proofs.QuicAssignIDsGeometry

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline

abbrev Machine := Arm64.State
abbrev g := Reg.gpr
abbrev reg (s : Machine) (n : BitVec 5) : Word := s.readReg64 (g n)

def load (dest src : BitVec 5) (off : Word) : Instr :=
  .ldr .W64 .X64 false (g dest) (.Offset (g src) off)

def store (src base : BitVec 5) (off : Word) : Instr :=
  .str .X64 (g src) (.Offset (g base) off)

def add (dest lhs rhs : BitVec 5) : Instr :=
  .addSubShift .W64 .ADD (g dest) (g lhs) (g rhs) .LSL 0

def immediate (n : BitVec 5) (value : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (g n) value 0

def cmp (left right : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (g left) (g right) .LSL 0

def minusOne (n : BitVec 5) : Instr :=
  .addSubImm .W64 .ADDS .xzr (g n) 1 false

def instructions : List Instr :=
  [load 1 1 0, add 1 0 1, load 2 0 928, add 2 0 2, load 3 1 2152,
   load 4 1 2080, immediate 5 352, cmp 3 4, .bCond .CS 76,
   load 6 1 2184, immediate 7 0, minusOne 6, .bCond .EQ 32,
   .dataProc3 .W64 .MADD (g 8) (g 6) (g 5) (g 2), load 9 8 32,
   minusOne 9, .bCond .NE 8, .logicalShift .W64 .ORR (g 7) .xzr (g 8) .LSL 0,
   load 6 8 24, .b (-32), .cbz .W64 false (g 7) 28,
   load 9 1 16, .logicalShift .W64 .ORR (g 9) (g 9) (g 3) .LSL 2,
   store 9 7 32, .addSubImm .W64 .ADD (g 3) (g 3) 1 false,
   store 3 1 2152, .b (-76), immediate 0 0, .ret .lr]

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetchAt {base : Address} {m : Memory} (image : HasImage base m) (i : Fin words.length) :
    (program base).fetchMem m (site base i) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := image i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem deterministic {base stop : Address} {s t u : Machine} {es fs : List Access}
    (left : Executes base stop es s t) (right : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done s ret =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | step _ next => exact False.elim (next ret)
  | step live next fetch tail ih =>
    cases right with
    | done _ ret => exact False.elim (next ret)
    | step _ _ fetch' tail' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

inductive Walk (base stop : Address) : List Access → Machine → Machine → Prop where
  | nil (s : Machine) : Walk base stop [] s s
  | cons {s t u : Machine} {i : Fin words.length} {es : List Access}
      (pc : s.pc = site base i.val) (loaded : HasImage base s.mem)
      (live : s.status = .Running) (notReturn : s.pc ≠ stop)
      (step : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
      (tail : Walk base stop es t u) :
      Walk base stop (observation (instructions[i.val]'(by exact i.isLt)) s :: es) s u

theorem Walk.append {base stop : Address} {s t u : Machine} {es fs : List Access}
    (first : Walk base stop es s t) (rest : Walk base stop fs t u) :
    Walk base stop (es ++ fs) s u := by
  induction first with
  | nil => exact rest
  | cons pc img live within head _ ih =>
    exact .cons pc img live within head (ih rest)

theorem Walk.execute {base stop : Address} {s t : Machine} {es : List Access}
    (walk : Walk base stop es s t) (ret : t.pc = stop) : Executes base stop es s t := by
  induction walk with
  | nil => exact .done _ ret
  | cons pc img live within head _ ih =>
    rw [← head] at ih
    exact .step live within (pc ▸ fetchAt img _) (ih ret)

structure Ready (base stop : Address) (s : Machine) : Prop where
  loaded : HasImage base s.mem
  live : s.status = .Running
  apart : ∀ i : Fin words.length, site base i.val ≠ stop

theorem atStep {base stop : Address} {s t : Machine} {i : Fin words.length} {e : Access}
    (ready : Ready base stop s) (pc : s.pc = site base i.val)
    (event : observation (instructions[i.val]'(by exact i.isLt)) s = e)
    (effect : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t) :
    Walk base stop [e] s t := by
  rw [← event]
  exact .cons pc ready.loaded ready.live (pc ▸ ready.apart i) effect (.nil _)

end Quic.AssignIDs.ARM64

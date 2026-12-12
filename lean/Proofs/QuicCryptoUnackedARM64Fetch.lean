import Expected.QuicCryptoUnackedARM64Baseline
import Proofs.QuicCryptoUnackedGeometry

namespace Quic.CryptoUnacked.ARM64

open Arm64 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev Machine := Arm64.State
abbrev Word := BitVec 64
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

def byteLoad (dest src : BitVec 5) (off : Word) : Instr :=
  .ldr .W32 .B8 false (g dest) (.Offset (g src) off)

def addImm (d r : BitVec 5) (n : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (g d) (g r) n false

def subImm (d r : BitVec 5) : Instr :=
  .addSubImm .W64 .SUB (g d) (g r) 1 false

def compareKind : Instr := .addSubImm .W32 .SUBS .xzr (g 12) 1 false

def compareSubtract (d : BitVec 5) : Instr :=
  .addSubImm .W64 .SUBS (g d) (g d) 1 false

def cbz (r : BitVec 5) (off : Word) : Instr := .cbz .W64 false (g r) off

def addScaled (d a b : BitVec 5) : Instr :=
  .addSubShift .W64 .ADD (g d) (g a) (g b) .LSL 7

def compareSelect (d a b : BitVec 5) (cc : CondCode) : Instr :=
  .condSelect .W64 .CSEL (g d) (g a) (g b) cc

def inputs : Instr := .ldp .W64 false (g 3) (g 4) (.Offset (g 1) 0)

def instructions : List Instr :=
  [inputs, add 3 0 3, immediate 5 496,
   .dataProc3 .W64 .MADD (g 5) (g 4) (g 5) (g 3),
   load 5 5 728, load 6 3 2216, cbz 6 120,
   load 7 3 2192, add 7 0 7, load 8 3 2200, addScaled 8 7 8,
   load 9 3 2208, addScaled 9 7 9,
   byteLoad 10 9 19, .tbz .W32 false (g 10) 0 68,
   byteLoad 10 9 18, cmp 10 4, .bCond .NE 56,
   byteLoad 10 9 20, addImm 11 9 24, cbz 10 44,
   byteLoad 12 11 0, compareKind, .bCond .NE 20,
   load 12 11 8, .logicalImm .W64 .AND (g 12) (g 12) 0xffffffffffff,
   cmp 12 5, compareSelect 5 12 5 .CC,
   addImm 11 11 16, subImm 10 10, .b (-40),
   addImm 9 9 128, cmp 9 8, compareSelect 9 7 9 .EQ,
   compareSubtract 6, .bCond .NE (-88), store 5 2 0, immediate 0 0, .ret .lr]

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

end Quic.CryptoUnacked.ARM64

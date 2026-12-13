import Expected.QuicStreamReadARM64

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline

abbrev CPU := Arm64.State

def load (dst src : BitVec 5) (off : Word) : Instr :=
  .ldr .W64 .X64 false (g dst) (.Offset (g src) off)

def instructions : List Instr :=
  [load 5 3 16,
   load 9 3 8,
   .addSubShift .W64 .SUBS (g 9) (g 9) (g 5) .LSL 0,
   .bCond .CC 236,
   load 6 2 8,
   .addSubShift .W64 .SUBS .xzr (g 9) (g 6) .LSL 0,
   .bCond .CC 224,
   .cbz .W64 false (g 6) 228,
   .addSubShift .W64 .ADD (g 4) (g 4) (g 5) .LSL 0,
   load 5 2 0,
   load 3 3 0,
   load 9 0 96,
   .bitfield .W64 .UBFM (g 10) (g 9) 62 63,
   .cbz .W64 true (g 10) 188,
   .addSubShift .W64 .SUBS (g 9) (g 9) (g 5) .LSL 0,
   .bCond .CC 180,
   .addSubShift .W64 .SUBS .xzr (g 9) (g 6) .LSL 0,
   .bCond .CC 172,
   load 10 0 88,
   .addSubShift .W64 .SUBS (g 5) (g 5) (g 10) .LSL 0,
   .bCond .CC 160,
   .addSubShift .W64 .ADD (g 9) (g 9) (g 5) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (g 3) (g 9) .LSL 0,
   .bCond .CC 148,
   .addSubImm .W64 .SUBS (g 3) (g 3) 16 false,
   .bCond .CC 140,
   load 7 0 72,
   .logicalShift .W64 .ORR (g 0) .xzr (g 9) .LSL 0,
   .cbz .W64 false (g 7) 124,
   .logicalImm .W64 .ANDS .xzr (g 7) 7,
   .bCond .NE 120,
   .addSubShift .W64 .SUBS (g 9) (g 3) (g 7) .LSL 0,
   .bCond .CC 112,
   .addSubShift .W64 .ADD (g 10) (g 1) (g 7) .LSL 0,
   load 2 10 8,
   .cbz .W64 false (g 2) 100,
   .addSubShift .W64 .SUBS .xzr (g 9) (g 2) .LSL 0,
   .bCond .CC 92,
   .addSubShift .W64 .SUBS (g 0) (g 0) (g 2) .LSL 0,
   .bCond .CC 84,
   load 7 10 0,
   .addSubShift .W64 .SUBS .xzr (g 5) (g 2) .LSL 0,
   .bCond .CS 60,
   .cbz .W64 false (g 6) (-60),
   .addSubImm .W64 .ADD (g 10) (g 10) 16 false,
   .addSubShift .W64 .ADD (g 10) (g 10) (g 5) .LSL 0,
   .addSubShift .W64 .SUB (g 2) (g 2) (g 5) .LSL 0,
   .ldr .W32 .B8 false (g 9) (.Offset (g 10) 0),
   .str .B8 (g 9) (.Offset (g 4) 0),
   .addSubImm .W64 .ADD (g 10) (g 10) 1 false,
   .addSubImm .W64 .ADD (g 4) (g 4) 1 false,
   .addSubImm .W64 .SUBS (g 6) (g 6) 1 false,
   .bCond .EQ 12,
   .addSubImm .W64 .SUBS (g 2) (g 2) 1 false,
   .bCond .NE (-28),
   .logicalShift .W64 .ORR (g 5) .xzr .xzr .LSL 0,
   .b (-112),
   .addSubShift .W64 .SUB (g 5) (g 5) (g 2) .LSL 0,
   .b (-120),
   .cbz .W64 false (g 0) 20,
   .moveWide .W64 .MOVZ (g 0) 2 0,
   .ret .lr,
   .moveWide .W64 .MOVZ (g 0) 1 0,
   .ret .lr,
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret .lr]

theorem decodeImage : words.map decode = instructions.map some := by
  decide +kernel

theorem fetchAt {base : Address} {m : Memory} (image : Image base m) (i : Fin words.length) :
    (program base).fetchMem m (site base i) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := image i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem Steps.deterministic {base resume : Word} {s t u : CPU} {left right : List Access}
    (h : Steps base resume s left t) (h' : Steps base resume s right u) :
    left = right ∧ t = u := by
  induction h generalizing u right with
  | returned _ ret _ =>
    cases h' with
    | returned => exact ⟨rfl, rfl⟩
    | step apart => exact False.elim (apart ret)
  | step apart _ fetched _ ih =>
    cases h' with
    | returned _ ret => exact False.elim (apart ret)
    | step _ _ fetched' tail' =>
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

inductive Walk (base stop : Address) : List Access → CPU → CPU → Prop where
  | nil (s : CPU) : Walk base stop [] s s
  | cons {s t u : CPU} {i : Fin words.length} {es : List Access}
      (pc : s.pc = site base i.val) (loaded : Image base s.mem)
      (live : s.status = .Running) (notReturn : s.pc ≠ stop)
      (step : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
      (tail : Walk base stop es t u) :
      Walk base stop (observe (instructions[i.val]'(by exact i.isLt)) s :: es) s u

theorem Walk.append {base stop : Address} {s t u : CPU} {es fs : List Access}
    (first : Walk base stop es s t) (rest : Walk base stop fs t u) :
    Walk base stop (es ++ fs) s u := by
  induction first with
  | nil => exact rest
  | cons pc img live within head _ ih =>
    exact .cons pc img live within head (ih rest)

theorem Walk.execute {base stop : Address} {s t : CPU} {es : List Access}
    (walk : Walk base stop es s t) (ret : t.pc = stop) (live : t.status = .Running) :
    Steps base stop s es t := by
  induction walk with
  | nil => exact .returned _ ret live
  | cons pc img running within head _ ih =>
    rw [← head] at ih
    exact .step within running (pc ▸ fetchAt img _) (ih ret live)

structure Ready (base stop : Address) (s : CPU) : Prop where
  loaded : Image base s.mem
  live : s.status = .Running
  apart : ∀ i : Fin words.length, site base i.val ≠ stop

theorem atStep {base stop : Address} {s t : CPU} {i : Fin words.length} {e : Access}
    (ready : Ready base stop s) (pc : s.pc = site base i.val)
    (event : observe (instructions[i.val]'(by exact i.isLt)) s = e)
    (effect : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t) :
    Walk base stop [e] s t := by
  rw [← event]
  exact .cons pc ready.loaded ready.live (pc ▸ ready.apart i) effect (.nil _)

end Quic.StreamRead.ARM64

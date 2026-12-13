import Expected.QuicCrxCompactARM64
import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev g := Reg.gpr

def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 2) (.Offset (g 0) 416),
   .addSubImm .W64 .SUBS .xzr (g 2) 4 false,
   .bCond .HI 264,
   .ldp .W64 false (g 3) (g 4) (.Offset (g 0) 400),
   .moveWide .W64 .MOVZ (g 5) 0 0,
   .cbz .W64 false (g 2) 76,
   .addSubImm .W64 .ADD (g 6) (g 0) 424 false,
   .ldp .W64 false (g 7) (g 5) (.Offset (g 6) 0),
   .addSubShift .W64 .SUBS .xzr (g 7) (g 5) .LSL 0,
   .bCond .CS 236,
   .cbz .W64 false (g 4) 16,
   .cbz .W64 true (g 7) 228,
   .addSubShift .W64 .SUBS .xzr (g 4) (g 5) .LSL 0,
   .bCond .HI 220,
   .logicalShift .W64 .ORR (g 8) .xzr (g 2) .LSL 0,
   .addSubImm .W64 .SUBS (g 8) (g 8) 1 false,
   .bCond .EQ 32,
   .ldp .W64 false (g 7) (g 9) (.PreIndex (g 6) 16),
   .addSubShift .W64 .SUBS .xzr (g 5) (g 7) .LSL 0,
   .bCond .CS 196,
   .addSubShift .W64 .SUBS .xzr (g 7) (g 9) .LSL 0,
   .bCond .CS 188,
   .logicalShift .W64 .ORR (g 5) .xzr (g 9) .LSL 0,
   .b (-32),
   .addSubShift .W64 .SUBS .xzr (g 4) (g 5) .LSL 0,
   .bCond .HI 172,
   .addSubShift .W64 .ADDS (g 7) (g 3) (g 5) .LSL 0,
   .bCond .CS 164,
   .bitfield .W64 .UBFM (g 7) (g 7) 62 63,
   .cbz .W64 true (g 7) 156,
   .addSubImm .W64 .SUBS .xzr (g 5) 4080 false,
   .bCond .HI 140,
   .cbz .W64 false (g 4) 152,
   .addSubShift .W64 .ADD (g 3) (g 3) (g 4) .LSL 0,
   .stp .W64 (g 3) .xzr (.Offset (g 0) 400),
   .addSubShift .W64 .SUB (g 5) (g 5) (g 4) .LSL 0,
   .addSubShift .W64 .ADD (g 6) (g 1) (g 4) .LSL 0,
   .moveWide .W64 .MOVZ (g 8) 0 0,
   .addSubShift .W64 .SUBS .xzr (g 8) (g 5) .LSL 0,
   .bCond .CS 20,
   .ldr .W32 .B8 false (g 7) (.RegOffset (g 6) (g 8) .UXTX 0),
   .str .B8 (g 7) (.RegOffset (g 1) (g 8) .UXTX 0),
   .addSubImm .W64 .ADD (g 8) (g 8) 1 false,
   .b (-20),
   .addSubImm .W64 .ADD (g 6) (g 0) 424 false,
   .logicalShift .W64 .ORR (g 8) .xzr (g 2) .LSL 0,
   .ldr .W64 .X64 false (g 9) (.Offset (g 6) 8),
   .addSubShift .W64 .SUB (g 9) (g 9) (g 4) .LSL 0,
   .stp .W64 .xzr (g 9) (.Offset (g 6) 0),
   .addSubImm .W64 .SUBS (g 8) (g 8) 1 false,
   .bCond .EQ 24,
   .ldp .W64 false (g 7) (g 9) (.PreIndex (g 6) 16),
   .addSubShift .W64 .SUB (g 7) (g 7) (g 4) .LSL 0,
   .addSubShift .W64 .SUB (g 9) (g 9) (g 4) .LSL 0,
   .stp .W64 (g 7) (g 9) (.Offset (g 6) 0),
   .b (-24),
   .ldr .W64 .X64 false (g 9) (.Offset (g 0) 432),
   .cbz .W64 true (g 9) 52,
   .addSubImm .W64 .SUB (g 2) (g 2) 1 false,
   .str .X64 (g 2) (.Offset (g 0) 416),
   .addSubImm .W64 .ADD (g 6) (g 0) 424 false,
   .cbz .W64 false (g 2) 36,
   .ldp .W64 false (g 7) (g 9) (.Offset (g 6) 16),
   .stp .W64 (g 7) (g 9) (.PostIndex (g 6) 16),
   .addSubImm .W64 .SUB (g 2) (g 2) 1 false,
   .b (-16),
   .moveWide .W64 .MOVZ (g 0) 1 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 0) 2 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

theorem decodeImage : words.map Arm64.decode = instructions.map some := by decide +kernel

theorem fetchImage (h : Image base m) (i : Fin words.length) :
    (program base).fetchMem m (site base i.val) = some instructions[i.val] := by
  obtain ⟨aligned, executable, word⟩ := h i
  have atSite := congrArg (fun xs : List (Option Instr) => xs[i.val]?) decodeImage
  dsimp only at atSite
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
  have parsed := Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, ne_self_iff_false, executable,
    Bool.not_true, word]
  exact parsed

theorem deterministic (base stop : Word) : Determinate (step base stop) := by
  intro s a b t u left right
  obtain ⟨_, _, i, fa, ea, ta⟩ := left
  obtain ⟨_, _, j, fb, eb, tb⟩ := right
  cases Option.some.inj (fa.symm.trans fb)
  exact ⟨ea.trans eb.symm, ta.trans tb.symm⟩

theorem stopped (h : s.cpu.pc = stop) (o : Observation) (t : State) :
    ¬ step base stop s o t := fun step => step.1 h

theorem atStep {base stop : Word} {s t : State} {i : Fin words.length} {o : Observation}
    (image : Image base s.cpu.mem) (live : s.cpu.status = .Running)
    (pc : s.cpu.pc = site base i.val) (away : site base i.val ≠ stop)
    (evaluation : (program base).evalInst instructions[i.val] s.cpu = t.cpu)
    (outside : t.outside = s.outside)
    (obs : observe instructions[i.val] s.cpu = o) :
    Chain (step base stop) s [o] t := by
  have fetched := fetchImage image i
  rw [← pc] at fetched
  refine .next ⟨pc ▸ away, live, instructions[i.val], fetched, obs.symm, ?_⟩ (.nil _)
  cases s
  cases t
  simp_all

end Quic.CrxCompact.ARM64

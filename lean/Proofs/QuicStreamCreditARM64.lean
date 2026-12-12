import Expected.QuicStreamCreditARM64Baseline
import Proofs.QuicStreamCreditArithmetic

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option maxHeartbeats 2000000

def instructions : List Instr :=
  [.moveWide .W64 .MOVN (.gpr 15) 0xc000 48,
    .ldr .W64 .X64 false (.gpr 9) (.Offset .x2 48),
    .logicalImm .W64 .ANDS .xzr (.gpr 9) 256, .bCond .NE 72,
    .ldr .W64 .X64 false (.gpr 10) (.Offset .x2 328),
    .addSubImm .W64 .ADDS .xzr (.gpr 10) 1 false, .bCond .NE 60,
    .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 112),
    .ldr .W64 .X64 false (.gpr 11) (.Offset .x2 312),
    .ldr .W64 .X64 false (.gpr 12) (.Offset .x2 336),
    .addSubShift .W64 .SUB (.gpr 13) (.gpr 12) (.gpr 11) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 10) .LSR 1, .bCond .HI 36,
    .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 10) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 15) .LSL 0,
    .condSelect .W64 .CSEL (.gpr 11) (.gpr 11) (.gpr 15) .LS,
    .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0, .bCond .LS 16,
    .str .X64 (.gpr 11) (.Offset .x2 336),
    .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 4096,
    .str .X64 (.gpr 9) (.Offset .x2 48),
    .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 104),
    .ldr .W64 .X64 false (.gpr 11) (.Offset .x1 2144),
    .ldr .W64 .X64 false (.gpr 12) (.Offset .x1 2128),
    .addSubShift .W64 .SUB (.gpr 13) (.gpr 12) (.gpr 11) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 10) .LSR 1, .bCond .HI 40,
    .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 10) .LSL 0,
    .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 15) .LSL 0,
    .condSelect .W64 .CSEL (.gpr 11) (.gpr 11) (.gpr 15) .LS,
    .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0, .bCond .LS 20,
    .str .X64 (.gpr 11) (.Offset .x1 2128),
    .ldr .W64 .X64 false (.gpr 9) (.Offset .x1 72),
    .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 128,
    .str .X64 (.gpr 9) (.Offset .x1 72),
    .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_at {base : Address} {m : Memory} (image : HasImage base m) (i : Fin words.length) :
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

theorem executes_deterministic {base stop : Address} {s t u : Arm64.State} {es fs : List Access}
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

end Quic.StreamCredit.ARM64

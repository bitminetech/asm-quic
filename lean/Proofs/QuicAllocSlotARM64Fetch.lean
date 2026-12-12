import Expected.QuicAllocSlotARM64

namespace Quic.AllocSlot.ARM64

open Arm64

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .logicalShift .W64 .ORR (.gpr 4) .xzr (.gpr 0) .LSL 0,
   .cbz .W64 false (.gpr 1) 76,
   .ldr .W32 .W32 false (.gpr 5) (.Offset (.gpr 4) 4),
   .cbz .W32 false (.gpr 5) 16,
   .addSubShift .W64 .ADD (.gpr 4) (.gpr 4) (.gpr 2) .LSL 0,
   .addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false,
   .b (-20),
   .ldr .W32 .W32 false (.gpr 5) (.Offset (.gpr 4) 0),
   .addSubImm .W32 .ADD (.gpr 5) (.gpr 5) 1 false,
   .str .W32 (.gpr 5) (.Offset (.gpr 4) 0),
   .moveWide .W32 .MOVZ (.gpr 5) 1 0,
   .str .W32 (.gpr 5) (.Offset (.gpr 4) 4),
   .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false,
   .str .X64 .xzr (.RegOffset (.gpr 4) (.gpr 2) .UXTX 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false,
   .bCond .NE (-12),
   .addSubShift .W64 .SUB (.gpr 4) (.gpr 4) (.gpr 0) .LSL 0,
   .str .X64 (.gpr 4) (.Offset (.gpr 3) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 1 0,
   .ret (.gpr 30)]

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_instruction {base : Word} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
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

theorem nextAt {base : Word} {s u t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (eval : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = u)
    (tail : Steps base events u t) : Steps base (observe base i.val s :: events) s t := by
  apply Steps.next pc _ tail
  rw [← eval]
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem steps_append {base : Word} {a b c : State} {xs ys : List Registered.Event}
    (left : Steps base xs a b) (right : Steps base ys b c) : Steps base (xs ++ ys) a c := by
  induction left with
  | nil => exact right
  | next pc step _ ih => exact .next pc step (ih right)

end Quic.AllocSlot.ARM64

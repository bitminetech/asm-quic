import Expected.QuicHeapAllocARM64

namespace Quic.HeapAlloc.ARM64

open Arm64

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 0) 952),
   .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUB (.gpr 9) (.gpr 8) 16 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0,
   .bCond .HI (200),
   .addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 16 false,
   .moveWide .W64 .MOVZ (.gpr 9) 6 0,
   .moveWide .W64 .MOVZ (.gpr 10) 64 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 1) .LSL 0,
   .bCond .CS (16),
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 10) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .b (-16),
   .logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 9) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 12) (.gpr 0) 968 false,
   .moveWide .W64 .MOVN (.gpr 13) 0 0,
   .ldr .W64 .X64 false (.gpr 14) (.RegOffset (.gpr 12) (.gpr 9) .UXTX 3),
   .addSubShift .W64 .SUBS .xzr (.gpr 14) (.gpr 13) .LSL 0,
   .bCond .NE (24),
   .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 8) .LSL 0,
   .bCond .EQ (136),
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 10) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .b (-28),
   .ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 0) 944),
   .addSubShift .W64 .ADD (.gpr 8) (.gpr 0) (.gpr 8) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 1) (.gpr 8) (.gpr 14) .LSL 0,
   .ldr .W64 .X64 false (.gpr 15) (.Offset (.gpr 1) 8),
   .str .X64 (.gpr 15) (.RegOffset (.gpr 12) (.gpr 9) .UXTX 3),
   .addSubShift .W64 .SUBS .xzr (.gpr 15) (.gpr 13) .LSL 0,
   .bCond .EQ (12),
   .addSubShift .W64 .ADD (.gpr 15) (.gpr 8) (.gpr 15) .LSL 0,
   .str .X64 (.gpr 13) (.Offset (.gpr 15) 16),
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 11) .LSL 0,
   .bCond .EQ (48),
   .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false,
   .bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 1 63,
   .addSubShift .W64 .ADD (.gpr 15) (.gpr 14) (.gpr 10) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 16) (.gpr 8) (.gpr 15) .LSL 0,
   .str .W32 (.gpr 9) (.Offset (.gpr 16) 0),
   .moveWide .W32 .MOVZ (.gpr 17) 1 0,
   .str .W32 (.gpr 17) (.Offset (.gpr 16) 4),
   .str .X64 (.gpr 13) (.Offset (.gpr 16) 8),
   .str .X64 (.gpr 13) (.Offset (.gpr 16) 16),
   .str .X64 (.gpr 15) (.RegOffset (.gpr 12) (.gpr 9) .UXTX 3),
   .b (-48),
   .str .W32 (.gpr 11) (.Offset (.gpr 1) 0),
   .str .W32 .xzr (.Offset (.gpr 1) 4),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 960),
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 0) 960),
   .addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 0) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 16 false,
   .b (8),
   .moveWide .W64 .MOVZ (.gpr 1) 0 0,
   .str .X64 (.gpr 1) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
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

theorem site_injective {base : Word} {i j : Fin words.length}
    (pc : base + BitVec.ofNat 64 (4 * i.val) = base + BitVec.ofNat 64 (4 * j.val)) :
    i = j := by
  have a := congrArg (· - base) pc
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  have il : i.val < 58 := i.isLt
  have jl : j.val < 58 := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4 * j.val < 2^64 by omega)] at b
  exact Fin.ext (by omega)

theorem steps_det {base : Word} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

theorem first_return_unique {base : Word} {s u t : State} {xs ys : List Registered.Event}
    (x : Steps base xs s u) (y : Steps base ys s t)
    (h : u.pc = t.pc)
    (outside : ∀ i : Fin words.length, u.pc ≠ base + BitVec.ofNat 64 (4*i.val)) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | nil s =>
    cases y with
    | nil => exact ⟨rfl, rfl⟩
    | next pc _ _ => exact False.elim (outside _ pc)
  | @next s v u i xs pc step rest ih =>
    cases y with
    | nil => exact False.elim (outside i (h.trans pc))
    | @next _ w _ j ys pc' step' tail =>
      have same : i = j := site_injective (pc.symm.trans pc')
      subst j
      have eq : v = w := steps_det step step'
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail h outside
      exact ⟨rfl, rfl⟩

end Quic.HeapAlloc.ARM64

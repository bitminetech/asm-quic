import Expected.QuicHeapFreeARM64

namespace Quic.HeapFree.ARM64

open Arm64

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 0x01#5) (.Offset (.gpr 0x01#5) 0x0000000000000000#64),
   .cbz .W64 false (.gpr 0x01#5) 0x00000000000000e4#64,
   .ldr .W64 .X64 false (.gpr 0x08#5) (.Offset (.gpr 0x00#5) 0x00000000000003b0#64),
   .addSubShift .W64 .SUB (.gpr 0x0c#5) (.gpr 0x01#5) (.gpr 0x08#5) .LSL 0,
   .addSubImm .W64 .SUB (.gpr 0x0c#5) (.gpr 0x0c#5) 0x010#12 false,
   .addSubShift .W64 .ADD (.gpr 0x08#5) (.gpr 0x00#5) (.gpr 0x08#5) .LSL 0,
   .ldr .W64 .X64 false (.gpr 0x0a#5) (.Offset (.gpr 0x00#5) 0x00000000000003b8#64),
   .dataProc1 .W64 .RBIT (.gpr 0x0a#5) (.gpr 0x0a#5),
   .dataProc1 .W64 .CLZ (.gpr 0x0a#5) (.gpr 0x0a#5),
   .addSubImm .W64 .ADD (.gpr 0x0d#5) (.gpr 0x00#5) 0x3c8#12 false,
   .addSubShift .W64 .ADD (.gpr 0x0e#5) (.gpr 0x08#5) (.gpr 0x0c#5) .LSL 0,
   .ldr .W32 .W32 false (.gpr 0x09#5) (.Offset (.gpr 0x0e#5) 0x0000000000000000#64),
   .moveWide .W64 .MOVZ (.gpr 0x0f#5) 0x0001#16 0,
   .dataProc2 .W64 .LSLV (.gpr 0x0f#5) (.gpr 0x0f#5) (.gpr 0x09#5),
   .ldr .W64 .X64 false (.gpr 0x10#5) (.Offset (.gpr 0x00#5) 0x00000000000003c0#64),
   .addSubShift .W64 .SUB (.gpr 0x10#5) (.gpr 0x10#5) (.gpr 0x0f#5) .LSL 0,
   .str .X64 (.gpr 0x10#5) (.Offset (.gpr 0x00#5) 0x00000000000003c0#64),
   .addSubShift .W64 .SUBS .xzr (.gpr 0x09#5) (.gpr 0x0a#5) .LSL 0,
   .bCond .CS 0x000000000000006c#64,
   .moveWide .W64 .MOVZ (.gpr 0x0f#5) 0x0001#16 0,
   .dataProc2 .W64 .LSLV (.gpr 0x0f#5) (.gpr 0x0f#5) (.gpr 0x09#5),
   .logicalShift .W64 .EOR (.gpr 0x0f#5) (.gpr 0x0c#5) (.gpr 0x0f#5) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 0x10#5) (.gpr 0x08#5) (.gpr 0x0f#5) .LSL 0,
   .ldr .W32 .W32 false (.gpr 0x11#5) (.Offset (.gpr 0x10#5) 0x0000000000000004#64),
   .cbz .W32 false (.gpr 0x11#5) 0x0000000000000054#64,
   .ldr .W32 .W32 false (.gpr 0x11#5) (.Offset (.gpr 0x10#5) 0x0000000000000000#64),
   .addSubShift .W64 .SUBS .xzr (.gpr 0x11#5) (.gpr 0x09#5) .LSL 0,
   .bCond .NE 0x0000000000000048#64,
   .ldr .W64 .X64 false (.gpr 0x01#5) (.Offset (.gpr 0x10#5) 0x0000000000000008#64),
   .ldr .W64 .X64 false (.gpr 0x02#5) (.Offset (.gpr 0x10#5) 0x0000000000000010#64),
   .addSubImm .W64 .ADDS .xzr (.gpr 0x02#5) 0x001#12 false,
   .bCond .EQ 0x0000000000000010#64,
   .addSubShift .W64 .ADD (.gpr 0x03#5) (.gpr 0x08#5) (.gpr 0x02#5) .LSL 0,
   .str .X64 (.gpr 0x01#5) (.Offset (.gpr 0x03#5) 0x0000000000000008#64),
   .b 0x0000000000000008#64,
   .str .X64 (.gpr 0x01#5) (.RegOffset (.gpr 0x0d#5) (.gpr 0x09#5) .UXTX 3),
   .addSubImm .W64 .ADDS .xzr (.gpr 0x01#5) 0x001#12 false,
   .bCond .EQ 0x000000000000000c#64,
   .addSubShift .W64 .ADD (.gpr 0x03#5) (.gpr 0x08#5) (.gpr 0x01#5) .LSL 0,
   .str .X64 (.gpr 0x02#5) (.Offset (.gpr 0x03#5) 0x0000000000000010#64),
   .str .W32 .xzr (.Offset (.gpr 0x10#5) 0x0000000000000004#64),
   .addSubShift .W64 .SUBS .xzr (.gpr 0x0f#5) (.gpr 0x0c#5) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 0x0c#5) (.gpr 0x0f#5) (.gpr 0x0c#5) .CC,
   .addSubImm .W64 .ADD (.gpr 0x09#5) (.gpr 0x09#5) 0x001#12 false,
   .b 0xffffffffffffff94#64,
   .addSubShift .W64 .ADD (.gpr 0x0e#5) (.gpr 0x08#5) (.gpr 0x0c#5) .LSL 0,
   .str .W32 (.gpr 0x09#5) (.Offset (.gpr 0x0e#5) 0x0000000000000000#64),
   .moveWide .W32 .MOVZ (.gpr 0x11#5) 0x0001#16 0,
   .str .W32 (.gpr 0x11#5) (.Offset (.gpr 0x0e#5) 0x0000000000000004#64),
   .ldr .W64 .X64 false (.gpr 0x11#5) (.RegOffset (.gpr 0x0d#5) (.gpr 0x09#5) .UXTX 3),
   .str .X64 (.gpr 0x11#5) (.Offset (.gpr 0x0e#5) 0x0000000000000008#64),
   .moveWide .W64 .MOVN (.gpr 0x01#5) 0x0000#16 0,
   .str .X64 (.gpr 0x01#5) (.Offset (.gpr 0x0e#5) 0x0000000000000010#64),
   .addSubImm .W64 .ADDS .xzr (.gpr 0x11#5) 0x001#12 false,
   .bCond .EQ 0x000000000000000c#64,
   .addSubShift .W64 .ADD (.gpr 0x01#5) (.gpr 0x08#5) (.gpr 0x11#5) .LSL 0,
   .str .X64 (.gpr 0x0c#5) (.Offset (.gpr 0x01#5) 0x0000000000000010#64),
   .str .X64 (.gpr 0x0c#5) (.RegOffset (.gpr 0x0d#5) (.gpr 0x09#5) .UXTX 3),
   .moveWide .W64 .MOVZ (.gpr 0x00#5) 0x0000#16 0,
   .ret (.gpr 0x1e#5)]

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
  have il : i.val < 60 := i.isLt
  have jl : j.val < 60 := j.isLt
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

end Quic.HeapFree.ARM64

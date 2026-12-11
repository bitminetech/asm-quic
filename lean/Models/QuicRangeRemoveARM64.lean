import Arm64.Trusted.ISA.Semantics

namespace Quic.RangeRemove.ARM64

open Arm64

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf9402402, 0xf9400021, 0xf100305f, 0x54000248, 0xeb02003f, 0x54000202,
   0x91014003, 0x91000424, 0xeb02009f, 0x54000102, 0x8b041065, 0xf94000a6,
   0xf94004a7, 0xf81f00a6, 0xf81f80a7, 0xaa0403e1, 0x17fffff7, 0xd1000442,
   0xf9002402, 0xd2800000, 0xd65f03c0, 0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 72),
   .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 2) 12 false,
   .bCond .HI 72,
   .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 2) .LSL 0,
   .bCond .CS 64,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 0) 80 false,
   .addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 1 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 2) .LSL 0,
   .bCond .CS 32,
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 3) (.gpr 4) .LSL 4,
   .ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 5) 0),
   .ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 5) 8),
   .str .X64 (.gpr 6) (.UnscaledOffset (.gpr 5) (-16)),
   .str .X64 (.gpr 7) (.UnscaledOffset (.gpr 5) (-8)),
   .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0,
   .b (-36),
   .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false,
   .str .X64 (.gpr 2) (.Offset (.gpr 0) 72),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

inductive CountedSteps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : CountedSteps prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → CountedSteps prog n t u →
      CountedSteps prog (n + 1) s u

end Quic.RangeRemove.ARM64

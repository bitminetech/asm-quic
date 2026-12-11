import Arm64.Trusted.ISA.Semantics

namespace Quic.RangeInsert.ARM64

open Arm64

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf9402403, 0xf9400021, 0xf100307f, 0x54000368, 0xeb03003f, 0x54000328,
   0xf100303f, 0x540002a0, 0xf100307f, 0x54000043, 0xd1000463, 0xf9400042,
   0x91014004, 0xaa0303e5, 0xeb0100bf, 0x54000109, 0x8b051086, 0xf85f00c7,
   0xf85f80c8, 0xf90000c7, 0xf90004c8, 0xd10004a5, 0x17fffff8, 0x8b011086,
   0xf90000c2, 0xf90004c2, 0x91000463, 0xf9002403, 0xd2800000, 0xd65f03c0,
   0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 72),
   .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 3) 12 false,
   .bCond .HI 108,
   .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0,
   .bCond .HI 100,
   .addSubImm .W64 .SUBS .xzr (.gpr 1) 12 false,
   .bCond .EQ 84,
   .addSubImm .W64 .SUBS .xzr (.gpr 3) 12 false,
   .bCond .CC 8,
   .addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false,
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0),
   .addSubImm .W64 .ADD (.gpr 4) (.gpr 0) 80 false,
   .logicalShift .W64 .ORR (.gpr 5) .xzr (.gpr 3) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 1) .LSL 0,
   .bCond .LS 32,
   .addSubShift .W64 .ADD (.gpr 6) (.gpr 4) (.gpr 5) .LSL 4,
   .ldr .W64 .X64 false (.gpr 7) (.UnscaledOffset (.gpr 6) (-16)),
   .ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 6) (-8)),
   .str .X64 (.gpr 7) (.Offset (.gpr 6) 0),
   .str .X64 (.gpr 8) (.Offset (.gpr 6) 8),
   .addSubImm .W64 .SUB (.gpr 5) (.gpr 5) 1 false,
   .b (-32),
   .addSubShift .W64 .ADD (.gpr 6) (.gpr 4) (.gpr 1) .LSL 4,
   .str .X64 (.gpr 2) (.Offset (.gpr 6) 0),
   .str .X64 (.gpr 2) (.Offset (.gpr 6) 8),
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false,
   .str .X64 (.gpr 3) (.Offset (.gpr 0) 72),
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

end Quic.RangeInsert.ARM64

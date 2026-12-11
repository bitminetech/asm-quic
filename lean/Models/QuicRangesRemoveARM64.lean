import Arm64.Trusted.ISA.Semantics

namespace Quic.RangesRemove.ARM64

open Arm64

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0x39400004, 0xa9400c22, 0xeb03009f, 0x54000208, 0xeb04005f, 0x540001c2,
   0x91002005, 0x91000446, 0xeb0400df, 0x540000c2, 0x8b0610a7, 0xa94020e3,
   0xa93f20e3, 0xaa0603e2, 0x17fffff9, 0xd1000484, 0x39000004, 0xd2800000,
   0xd65f03c0, 0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0),
   .ldp .W64 false (.gpr 2) (.gpr 3) (.Offset (.gpr 1) 0),
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0,
   .bCond .HI 64,
   .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 4) .LSL 0,
   .bCond .CS 56,
   .addSubImm .W64 .ADD (.gpr 5) (.gpr 0) 8 false,
   .addSubImm .W64 .ADD (.gpr 6) (.gpr 2) 1 false,
   .addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0,
   .bCond .CS 24,
   .addSubShift .W64 .ADD (.gpr 7) (.gpr 5) (.gpr 6) .LSL 4,
   .ldp .W64 false (.gpr 3) (.gpr 8) (.Offset (.gpr 7) 0),
   .stp .W64 (.gpr 3) (.gpr 8) (.Offset (.gpr 7) (-16)),
   .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 6) .LSL 0,
   .b (-28),
   .addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false,
   .str .B8 (.gpr 4) (.Offset (.gpr 0) 0),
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

end Quic.RangesRemove.ARM64

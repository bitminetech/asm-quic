import Arm64.Trusted.ISA.Semantics

namespace Quic.PersistentCongestion.ARM64

open Arm64

/-- Linked instruction words measured in all three ARM64 target runners. -/
def words : List (BitVec 32) :=
  [0xf9447402, 0xd37efc43, 0xb50002e3, 0xd37ef442, 0xd2807d03, 0xeb03005f,
   0x9a832042, 0xf9447003, 0xab030042, 0x54000202, 0xf9441803, 0xab030042,
   0x540001a2, 0xab020043, 0x54000162, 0xab020062, 0x54000122, 0xf9400023,
   0xeb03005f, 0x540000c2, 0xf9446802, 0xd2812c03, 0xf9045c03, 0xf904641f,
   0xf9046c02, 0xd2800000, 0xd65f03c0]

private def load (d b : BitVec 5) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)

private def store (d : Reg) (off : BitVec 64) : Instr :=
  .str .X64 d (.Offset (.gpr 0) off)

private def addFlags (d a b : BitVec 5) : Instr :=
  .addSubShift .W64 .ADDS (.gpr d) (.gpr a) (.gpr b) .LSL 0

private def compare : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0

def instructions : List Instr :=
  [load 2 0 0x8e8, .bitfield .W64 .UBFM (.gpr 3) (.gpr 2) 62 63,
   .cbz .W64 true (.gpr 3) 92, .bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 62 61,
   .moveWide .W64 .MOVZ (.gpr 3) 1000 0, compare,
   .condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 3) .CS,
   load 3 0 0x8e0, addFlags 2 2 3, .bCond .CS 64,
   load 3 0 0x830, addFlags 2 2 3, .bCond .CS 52,
   addFlags 3 2 2, .bCond .CS 44, addFlags 2 3 2, .bCond .CS 36,
   load 3 1 0, compare, .bCond .CS 24, load 2 0 0x8d0,
   .moveWide .W64 .MOVZ (.gpr 3) 2400 0,
   store (.gpr 3) 0x8b8, store .xzr 0x8c8, store (.gpr 2) 0x8d8,
   .moveWide .W64 .MOVZ (.gpr 0) 0 0, .ret (.gpr 30)]

def DecodeExpected : Prop := words.map decode = instructions.map some

end Quic.PersistentCongestion.ARM64

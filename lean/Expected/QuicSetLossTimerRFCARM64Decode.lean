import Expected.QuicSetLossTimerRFCArtifact
import Expected.QuicSetLossTimerARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

def bytes : List UInt8 := Artifact.image .linuxArm

def words : List (BitVec 32) :=
  (List.range (bytes.length / 4)).map fun i =>
    bytes[4 * i + 3]!.toBitVec ++ bytes[4 * i + 2]!.toBitVec ++
    bytes[4 * i + 1]!.toBitVec ++ bytes[4 * i]!.toBitVec

def program (base : Word) : Program := Program.ofWords base words

private def load (target source : BitVec 5) (offset : Word) : Instr :=
  .ldr .W64 .X64 false (.gpr target) (.Offset (.gpr source) offset)

def amplification : List Instr := [
  load 9 19 16,
  .cbz .W64 false (.gpr 9) 52,
  load 9 19 72,
  .tbz .W32 true (.gpr 9) 5 44,
  load 9 19 0x930,
  .moveWide .W64 .MOVZ (.gpr 10) 3 0,
  .dataProc3 .W64 .MADD (.gpr 11) (.gpr 9) (.gpr 10) .xzr,
  .dataProc3 .W64 .UMULH (.gpr 12) (.gpr 9) (.gpr 10) .xzr,
  load 10 19 0x938,
  .addSubImm .W64 .ADDS (.gpr 10) (.gpr 10) 1200 false,
  .condSelect .W64 .CSINC (.gpr 13) .xzr .xzr .CC,
  .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0,
  .addSubCarry .W64 .SUBS .xzr (.gpr 12) (.gpr 13),
  .bCond .CC 272
]

def antiDeadlock : List Instr := [
  .addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false,
  .bCond .NE 116,
  load 9 22 488,
  .cbz .W64 true (.gpr 9) 108,
  load 9 19 16,
  .cbz .W64 true (.gpr 9) 100,
  load 9 19 72,
  .logicalImm .W64 .ANDS .xzr (.gpr 9) 8,
  .bCond .NE 88,
  load 9 19 856,
  .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false,
  .bCond .NE 76
]

def DecodeExpected : Prop :=
  ((words.drop 26).take amplification.length).map decode = amplification.map some ∧
  ((words.drop 77).take antiDeadlock.length).map decode = antiDeadlock.map some

end Quic.SetLossTimer.RFC9002.ARM64

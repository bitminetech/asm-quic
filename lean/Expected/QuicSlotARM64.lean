import Expected.QuicSlotCall
import Arm64.Trusted.ISA.Semantics

namespace Quic.Slot.ARM64

open Arm64 Quic.Put24.Contract
open Quic.ConnAt.Registered (littleEndian)

def words : List (BitVec 32) :=
  (Registered.retireSites .linuxArm).map fun (off, _) =>
    BitVec.ofNat 32 (littleEndian (((Registered.image .linuxArm).drop off).take 4))

def instructions : List Arm64.Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 3) 0),
   .ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 1) 0),
   .logicalShift .W32 .ORR (.gpr 7) .xzr (.gpr 3) .LSL 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0,
   .bCond .CS 44,
   .ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 2) 0),
   .dataProc3 .W64 .MADD (.gpr 7) (.gpr 7) (.gpr 6) .xzr,
   .ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 0) 0),
   .addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 6) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 6) (.gpr 4) (.gpr 7) .LSL 0,
   .ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 6) 0),
   .addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 3) .LSR 32,
   .bCond .NE 12,
   .ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 6) 4),
   .cbz .W32 true (.gpr 8) 8,
   .moveWide .W64 .MOVZ (.gpr 7) 0 0,
   .str .X64 (.gpr 7) (.Offset (.gpr 5) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : Word) : Program := Program.ofWords base words

def DecodeExpected : Prop :=
  words.map Arm64.decode = instructions.map some ∧
  (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = Registered.image .linuxArm

def eval (p : Program) (start : State) (path : List Nat) : State :=
  path.foldl (fun s i => p.evalInst (instructions[i]?.getD .nop) s) start

def readInput (s : State) (reg : BitVec 5) : Word := s.mem.read64 (s.readReg64 (.gpr reg))

def firstSegment := [0, 1, 2, 3, 4]
def prefixBranch (p : Program) (s : State) : State := eval p s firstSegment

def FirstBranchExpected : Prop :=
  ∀ p s,
    s.mem.canRead (s.readReg64 (.gpr 3)) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true →
    let t := prefixBranch p s
    t.status = s.status ∧ t.mem = s.mem ∧
    t.pc = s.pc + (if index (readInput s 3) < (readInput s 1).toNat then 20 else 60)

end Quic.Slot.ARM64

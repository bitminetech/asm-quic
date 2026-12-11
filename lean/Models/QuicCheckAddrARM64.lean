import Arm64.Trusted.ISA.Semantics

namespace Quic.CheckAddr.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400002, 0x927ef842, 0xd27e0042, 0xf9400403, 0xaa434042,
   0xf100005f, 0x9a9f17e2, 0xf9000022, 0xd2800000, 0xd65f03c0]

def imageBytes : List UInt8 :=
  words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i => UInt8.ofBitVec (w.extractLsb' (8 * i) 8)

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .logicalImm .W64 .AND .x2 .x2 0xfffffffffffffffd,
   .logicalImm .W64 .EOR .x2 .x2 4,
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .logicalShift .W64 .ORR .x2 .x2 .x3 .LSR 16,
   .addSubImm .W64 .SUBS .xzr .x2 0 false,
   .condSelect .W64 .CSINC .x2 .xzr .xzr .NE,
   .str .X64 .x2 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[i.val]

def executePrefix (base : BitVec 64) (s : State) (n : Nat) : State :=
  (instructions.take n).foldl (fun state inst => (program base).evalInst inst state) s

def observe (s : State) (inst : Instr) :
    BitVec 64 × Option (BitVec 64 × Nat) × Option (BitVec 64 × Nat) :=
  (s.pc,
   match inst with
   | .ldr .W64 .X64 false _ (.Offset reg offset) => some (s.readReg64 reg + offset, 8)
   | _ => none,
   match inst with
   | .str .X64 _ (.Offset reg offset) => some (s.readReg64 reg + offset, 8)
   | _ => none)

def trace (base : BitVec 64) (s : State) :=
  (List.range instructions.length).map fun n => observe (executePrefix base s n) instructions[n]!

inductive CountedSteps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : CountedSteps prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → CountedSteps prog n t u →
      CountedSteps prog (n + 1) s u

end Quic.CheckAddr.ARM64

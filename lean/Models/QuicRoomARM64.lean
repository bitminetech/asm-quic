import Arm64.Trusted.ISA.Semantics

namespace Quic.Room.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400003, 0xd1006063, 0xf9400804, 0xcb040063, 0xf9400024,
   0xeb040063, 0x9a8333e3, 0xf9000043, 0xd2800000, 0xd65f03c0]

def imageBytes : List UInt8 :=
  words.flatMap fun (w : BitVec 32) => (List.range 4).map fun i => UInt8.ofBitVec (w.extractLsb' (8 * i) 8)

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 0),
   .addSubImm .W64 .SUB .x3 .x3 24 false,
   .ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .addSubShift .W64 .SUB .x3 .x3 .x4 .LSL 0,
   .ldr .W64 .X64 false .x4 (.Offset .x1 0),
   .addSubShift .W64 .SUBS .x3 .x3 .x4 .LSL 0,
   .condSelect .W64 .CSEL .x3 .xzr .x3 .CC,
   .str .X64 .x3 (.Offset .x2 0),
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

end Quic.Room.ARM64

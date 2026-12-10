import Arm64.Trusted.ISA.Semantics

namespace Quic.RingFree.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9445402, 0xf9444c03, 0xeb03005f, 0x9a9f27e2,
   0xf9000022, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0x8a8),
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x898),
   .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0,
   .condSelect .W64 .CSINC (.gpr 2) .xzr .xzr .CS,
   .str .X64 (.gpr 2) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

def executeDecoded (base : BitVec 64) (s : State) : State :=
  instructions.foldl (fun state inst => (program base).evalInst inst state) s

def executePrefix (base : BitVec 64) (s : State) (n : Nat) : State :=
  (instructions.take n).foldl (fun state inst => (program base).evalInst inst state) s

abbrev TraceEvent := BitVec 64 × Option (BitVec 64 × Nat) × Option (BitVec 64 × Nat)

def observe (s : State) (inst : Instr) : TraceEvent :=
  (s.pc,
   match inst with
   | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr 0) offset) =>
       some (s.readReg64 (.gpr 0) + offset, 8)
   | _ => none,
   match inst with
   | .str .X64 (.gpr 2) (.Offset (.gpr 1) 0) => some (s.readReg64 (.gpr 1), 8)
   | _ => none)

def modeledTrace (base : BitVec 64) (s : State) : List TraceEvent :=
  (List.range 7).map (fun i => observe (executePrefix base s i) instructions[i]!)

inductive CountedSteps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : CountedSteps prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → CountedSteps prog n t u →
      CountedSteps prog (n + 1) s u

end Quic.RingFree.ARM64

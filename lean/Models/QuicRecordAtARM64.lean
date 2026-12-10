import Arm64.Trusted.ISA.Semantics

namespace Quic.RecordAt.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9445003, 0xf9400024, 0x8b040063, 0xf9444c04, 0xeb040064, 0x9a832083,
   0xd379e063, 0xf9444804, 0x8b030083, 0xf9000043, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x8a0),
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 1) 0),
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0x898),
   .addSubShift .W64 .SUBS (.gpr 4) (.gpr 3) (.gpr 4) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 3) (.gpr 4) (.gpr 3) .CS,
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 57 56,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0x890),
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 4) (.gpr 3) .LSL 0,
   .str .X64 (.gpr 3) (.Offset (.gpr 2) 0),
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
   | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr src) offset) =>
       some (s.readReg64 (.gpr src) + offset, 8)
   | _ => none,
   match inst with
   | .str .X64 (.gpr 3) (.Offset (.gpr 2) 0) => some (s.readReg64 (.gpr 2), 8)
   | _ => none)

def modeledTrace (base : BitVec 64) (s : State) : List TraceEvent :=
  (List.range 12).map (fun i => observe (executePrefix base s i) instructions[i]!)

inductive CountedSteps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : CountedSteps prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → CountedSteps prog n t u →
      CountedSteps prog (n + 1) s u

end Quic.RecordAt.ARM64

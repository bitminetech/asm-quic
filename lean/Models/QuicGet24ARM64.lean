import Arm64.Trusted.ISA.Semantics

namespace Quic.Get24.ARM64

open Arm64

/-- Expected words for the nine instructions in the callable symbol. The built
artifact and the loaded program remain separate verification obligations. -/
def words : List (BitVec 32) :=
  [0x39400004, 0x39400402, 0x39400803, 0x53103c84, 0x2a022084,
   0x2a030084, 0xf9000024, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0),
   .ldr .W32 .B8 false (.gpr 2) (.Offset (.gpr 0) 1),
   .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 2),
   .bitfield .W32 .UBFM (.gpr 4) (.gpr 4) 16 15,
   .logicalShift .W32 .ORR (.gpr 4) (.gpr 4) (.gpr 2) .LSL 8,
   .logicalShift .W32 .ORR (.gpr 4) (.gpr 4) (.gpr 3) .LSL 0,
   .str .X64 (.gpr 4) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

/-- State after the three successful input loads. -/
def afterLoads (s : State) : State :=
  let a := s.readReg64 (.gpr 0)
  let s1 := (s.writeReg64 (.gpr 4) ((s.mem.read8 a).zeroExtend 64)).advancePC
  let s2 := (s1.writeReg64 (.gpr 2) ((s.mem.read8 (a + 1)).zeroExtend 64)).advancePC
  (s2.writeReg64 (.gpr 3) ((s.mem.read8 (a + 2)).zeroExtend 64)).advancePC

/-- The three arithmetic instructions after the loads. -/
def arithmetic (base : BitVec 64) (s : State) : State :=
  [.bitfield .W32 .UBFM (.gpr 4) (.gpr 4) 16 15,
   .logicalShift .W32 .ORR (.gpr 4) (.gpr 4) (.gpr 2) .LSL 8,
   .logicalShift .W32 .ORR (.gpr 4) (.gpr 4) (.gpr 3) .LSL 0].foldl
     (fun state instruction => (program base).evalInst instruction state) s

/-- Remaining store, status, and return instructions after the loads and arithmetic. -/
def finish (base : BitVec 64) (s : State) : State :=
  [.str .X64 (.gpr 4) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0, .ret (.gpr 30)].foldl
     (fun state instruction => (program base).evalInst instruction state) s

/-- Execute the explicit instruction list; this does not establish fetch. -/
def executeDecoded (base : BitVec 64) (s : State) : State :=
  instructions.foldl (fun state instruction => (program base).evalInst instruction state) s

def executePrefix (base : BitVec 64) (s : State) (n : Nat) : State :=
  (instructions.take n).foldl (fun state instruction => (program base).evalInst instruction state) s

/-- Architectural instruction address, optional data read and data write. -/
abbrev TraceEvent := BitVec 64 × Option (BitVec 64 × Nat) × Option (BitVec 64 × Nat)

def observe (s : State) (inst : Instr) : TraceEvent :=
  (s.pc,
    match inst with
    | .ldr .W32 .B8 false (.gpr _) (.Offset (.gpr 0) offset) => some (s.readReg64 (.gpr 0) + offset, 1)
    | _ => none,
    match inst with
    | .str .X64 (.gpr 4) (.Offset (.gpr 1) 0) => some (s.readReg64 (.gpr 1), 8)
    | _ => none)

def modeledTrace (base : BitVec 64) (s : State) : List TraceEvent :=
  (List.range 9).map (fun i => observe (executePrefix base s i) instructions[i]!)

def expectedTrace (base input output : BitVec 64) : List TraceEvent :=
  [(base, some (input, 1), none), (base + 4, some (input + 1, 1), none),
   (base + 8, some (input + 2, 1), none), (base + 12, none, none),
   (base + 16, none, none), (base + 20, none, none),
   (base + 24, none, some (output, 8)), (base + 28, none, none),
   (base + 32, none, none)]

inductive CountedSteps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : CountedSteps prog 0 s s
  | next {n : Nat} {s t u : State} : Step prog s t → CountedSteps prog n t u →
      CountedSteps prog (n + 1) s u

/-- State outside integer registers, PC, memory, and execution status. -/
def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running }

/-- Loader condition for each instruction word. This does not assert that the
built object contains the words; artifact binding is a separate obligation. -/
def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

end Quic.Get24.ARM64

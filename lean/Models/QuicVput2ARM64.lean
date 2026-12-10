import Arm64.Trusted.ISA.Semantics

namespace Quic.Vput2.ARM64
open Arm64

/-- Candidate instruction words. The frozen artifact check must bind these to the target object. -/
def words : List (BitVec 32) :=
  [0xf9400002, 0xd348fc43, 0x321a0063, 0x39000023,
   0x39000422, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .W64 false .x2 (.Offset .x0 0),
   .bitfield .W64 .UBFM .x3 .x2 8 63,
   .logicalImm .W32 .ORR .x3 .x3 0x0000004000000040,
   .str .B8 .x3 (.Offset .x1 0),
   .str .B8 .x2 (.Offset .x1 1),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

/-- The loader places the seven words in executable aligned memory. -/
def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

def execute (base : BitVec 64) (s : State) : State :=
  instructions.foldl (fun state instr => (program base).evalInst instr state) s

def prefixState (base : BitVec 64) (s : State) : Nat → State
  | 0 => s
  | n + 1 => (program base).evalInst instructions[n]! (prefixState base s n)

inductive Steps (prog : Program) : Nat → State → State → Prop where
  | zero (s : State) : Steps prog 0 s s
  | snoc {n : Nat} {s t u : State} : Steps prog n s t → Step prog t u → Steps prog (n + 1) s u


end Quic.Vput2.ARM64

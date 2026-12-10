import Arm64.Trusted.ISA.Semantics

namespace Quic.Put16.ARM64

open Arm64

/-- Words observed in the Linux ARM64 object built with LLVM 23.1.5.
This list is not yet bound to a final linked artifact. -/
def words : List (BitVec 32) :=
  [0xb9400002, 0x53087c42, 0x39000022, 0x39400002,
   0x39000422, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W32 .W32 false .x2 (.Offset .x0 0),
   .bitfield .W32 .UBFM .x2 .x2 8 31,
   .str .B8 .x2 (.Offset .x1 0),
   .ldr .W32 .B8 false .x2 (.Offset .x0 0),
   .str .B8 .x2 (.Offset .x1 1),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def program (base : BitVec 64) : Program :=
  Program.ofWords base words [] noSyscalls

/-- The loader provides the recorded instruction words with execute permission. -/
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

end Quic.Put16.ARM64

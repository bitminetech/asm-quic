import Arm64.Trusted.ISA.Semantics

namespace Quic.Put24.ARM64
open Arm64

/-- Candidate instruction words. The frozen artifact check must bind these to the target object. -/
def words : List (BitVec 32) :=
  [0xb9400002, 0x53107c43, 0x39000023, 0x53087c43,
   0x39000423, 0x39000822, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W32 .W32 false .x2 (.Offset .x0 0),
   .bitfield .W32 .UBFM .x3 .x2 16 31,
   .str .B8 .x3 (.Offset .x1 0),
   .bitfield .W32 .UBFM .x3 .x2 8 31,
   .str .B8 .x3 (.Offset .x1 1),
   .str .B8 .x2 (.Offset .x1 2),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

/-- The loader places the eight words in executable aligned memory. -/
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


end Quic.Put24.ARM64

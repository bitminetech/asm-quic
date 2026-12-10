import Requirements.QuicVput2ARM64

namespace Quic.Vput2.ARM64
open Arm64

inductive Observation where
  | fetch (address : BitVec 64)
  | read (address : BitVec 64) (size : Nat)
  | write (address : BitVec 64) (size : Nat)
  | returnTo (address : BitVec 64)
  deriving DecidableEq

/-- Architectural observation projection; correspondence with hardware is a
    declared target-profile boundary. Values are intentionally absent. -/
def observations (base : BitVec 64) (s : State) : List Observation :=
  let p0 := prefixState base s 0
  let p1 := prefixState base s 1
  let p2 := prefixState base s 2
  let p3 := prefixState base s 3
  let p4 := prefixState base s 4
  let p5 := prefixState base s 5
  let p6 := prefixState base s 6
  [.fetch p0.pc, .read (p0.readReg64 .x0) 8,
   .fetch p1.pc, .fetch p2.pc, .fetch p3.pc, .write (p3.readReg64 .x1) 1,
   .fetch p4.pc, .write (p4.readReg64 .x1 + 1) 1,
   .fetch p5.pc, .fetch p6.pc, .returnTo (p6.readReg64 .lr)]

def observeInstruction (inst : Instr) (s : State) : Option (List Observation) :=
  let fetch := Observation.fetch s.pc
  match inst with
  | .ldr _ size _ _ addr => some [fetch, .read (evalAddrMode s addr).1 size.bytes]
  | .str size _ addr => some [fetch, .write (evalAddrMode s addr).1 size.bytes]
  | .bitfield .. => some [fetch]
  | .logicalImm .. => some [fetch]
  | .moveWide .. => some [fetch]
  | .ret reg => some [fetch, .returnTo (s.readReg64 reg)]
  | _ => none

def instructionObservations (base : BitVec 64) (s : State) : List (Option (List Observation)) :=
  (List.range instructions.length).map fun i => observeInstruction instructions[i]! (prefixState base s i)

def PublicEquivalent (base₁ : BitVec 64) (s₁ : State) (base₂ : BitVec 64) (s₂ : State) : Prop :=
  base₁ = base₂ ∧ s₁.readReg64 .x0 = s₂.readReg64 .x0 ∧
    s₁.readReg64 .x1 = s₂.readReg64 .x1 ∧ s₁.readReg64 .lr = s₂.readReg64 .lr

end Quic.Vput2.ARM64

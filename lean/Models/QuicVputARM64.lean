import Arm64.Trusted.ISA.Semantics

namespace Quic.Vput.ARM64
open Arm64

/-- Exact leaf image in instruction-word order. -/
def words : List (BitVec 32) :=
  [0xf9400003, 0xd2800024, 0xf101007f, 0x540001c3, 0xd2800044, 0xf140107f,
   0x54000143, 0xd2800084, 0xd2a80005, 0xeb05007f, 0x54000083, 0xd2800104,
   0xb2420463, 0x14000004, 0xb2610063, 0x14000002, 0xb2720063, 0xf9400025,
   0xeb0400bf, 0x54000163, 0xf9000044, 0x91002045, 0x8b0400a5, 0xd10004a5,
   0x390000a3, 0xd348fc63, 0xf1000484, 0x54ffff81, 0xd2800000, 0xd65f03c0,
   0xd2800020, 0xd65f03c0]

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

inductive Observation where
  | fetch (address : BitVec 64)
  | read (address : BitVec 64) (size : Nat)
  | write (address : BitVec 64) (size : Nat)
  | returnTo (address : BitVec 64)
  deriving DecidableEq

def observe (inst : Instr) (s : State) : List Observation :=
  .fetch s.pc ::
    match inst with
    | .ldr _ size _ _ addr => [.read (evalAddrMode s addr).1 size.bytes]
    | .str size _ addr => [.write (evalAddrMode s addr).1 size.bytes]
    | .ret reg => [.returnTo (s.readReg64 reg)]
    | _ => []

/-- Step the pinned decoder and evaluator at the current PC. -/
def run (prog : Program) : Nat → State → Option (State × List Observation)
  | 0, s => some (s, [])
  | n + 1, s => do
      if s.status = .Running then
        let inst ← prog.fetchMem s.mem s.pc
        let (final, trace) ← run prog n (prog.evalInst inst s)
        return (final, observe inst s ++ trace)
      else none

end Quic.Vput.ARM64

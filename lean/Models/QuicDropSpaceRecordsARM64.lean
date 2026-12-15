import Arm64.Trusted.ISA.Semantics
import Models.QuicDropSpaceRecordsLinked

namespace Quic.DropSpaceRecords.ARM64

open Arm64
open Quic.Put24.Contract (Profile)

abbrev Word := BitVec 64

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def program : Program := Program.ofWords 0 []

def words (image : Linked.Image) : List (BitVec 32) :=
  (List.range (image.bytes.length / 4)).map fun i =>
    image.bytes[4 * i + 3]!.toBitVec ++ image.bytes[4 * i + 2]!.toBitVec ++
    image.bytes[4 * i + 1]!.toBitVec ++ image.bytes[4 * i]!.toBitVec

def body : List (BitVec 32) := words (Linked.retirement .linuxArm)

def code (i : Nat) : Instr := (decode body[i]!).getD (.b 0)

def addr (base : Word) (index : Nat) : Word := base + BitVec.ofNat 64 (4 * index)

def ImageAt (base : Word) (memory : Memory) (image : List (BitVec 32)) : Prop :=
  ∀ i : Fin image.length,
    let location := addr base i.val
    location.toNat % 4 = 0 ∧ memory.canExec location 4 = true ∧ memory.read32 location = image[i.val]

inductive Event where
  | nested (e : Word × Option (Word × Nat) × Option (Word × Nat))
  | fetch (address : Word)
  | read (address : Word) (length : Nat)
  | write (address : Word) (length : Nat)
  deriving DecidableEq

def reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)
def set (s : State) (r : BitVec 5) (value : Word) : State := s.writeReg64 (.gpr r) value

def observe (s : State) (i : Instr) : List Event :=
  .fetch s.pc :: match i with
    | .ldr .W64 .X64 false _ (.Offset r offset) => [.read (s.readReg64 r + offset) 8]
    | .str .X64 _ (.Offset r offset) => [.write (s.readReg64 r + offset) 8]
    | .stp .W64 _ _ (.PreIndex r offset) | .stp .W64 _ _ (.Offset r offset) =>
      [.write (s.readReg64 r + offset) 16]
    | .ldp .W64 _ _ _ (.Offset r offset) => [.read (s.readReg64 r + offset) 16]
    | .ldp .W64 _ _ _ (.PostIndex r _) => [.read (s.readReg64 r) 16]
    | _ => []

/-- Each instruction is fetched from live executable memory, then evaluated
by the pinned Arm semantics. The program has no external hooks. -/
inductive Fetched : State → List Event → State → Prop where
  | done (s : State) : Fetched s [] s
  | step {s t : State} {i : Instr} {tail : List Event}
      (running : s.status = .Running)
      (fetch : program.fetchMem s.mem s.pc = some i)
      (remaining : Fetched (program.evalInst i s) tail t) :
      Fetched s (observe s i ++ tail) t

end Quic.DropSpaceRecords.ARM64
